{-# LANGUAGE LambdaCase #-}

-- | constraint-generating type inference
module Hmmm.Infer (
    Context,
    FreeVarCount,
    Infer,
    infer,
    runInfer,
    generalize,
    typeOf,
    typeOfProgram,
    programContext,
) where

import Control.Monad ((>=>))
import Control.Monad.Except
import Control.Monad.Identity
import Control.Monad.RWS
import Data.Foldable (traverse_)
import qualified Data.Map as M
import qualified Data.Set as S
import Hmmm.Syntax
import Hmmm.Types
import Hmmm.Unify

type Context = M.Map Name Polytype

type FreeVarCount = Int

data InferState = InferState
    { freeVarCount :: FreeVarCount
    -- ^ count of bound type variables
    , holes :: M.Map Name TypeMaybe
    -- ^ the named holes of the current top-level definition, so each @_name@ is one type
    }

-- | the state at the start of inference
initInfer :: InferState
initInfer = InferState 0 M.empty

{- | RWS Monad with:
Reader: typing context
Writer: list of equality constraints
State:  count of bound type variables, and named holes
-}
type Infer t = RWST Context [Constraint] InferState (Except TypeError) t

-- | universal closure over Type t
generalize :: Context -> TypeMaybe -> Polytype
generalize ctx t = ForAll vs t
  where
    ctxvs = freeTypeVars $ M.elems ctx
    tvs = freeTypeVars t
    vs = S.difference tvs ctxvs

{- | replace quantified variables with fresh type variables
eg. ForAll a, a -> a => t0 -> t0
which could then become Int -> Int
-}
instantiate :: Polytype -> Infer TypeMaybe
instantiate (ForAll qvs t) = do
    let qvsl = S.toList qvs
    ftvs <- traverse (const fresh) qvsl
    let subst = M.fromList (zip qvsl ftvs)
    return $ applySubst subst t

-- | create a new inference with constraint a=b
constrain :: Origin -> TypeMaybe -> TypeMaybe -> Infer ()
constrain o a b = tell [Constraint o a b]

-- | get a new, free type variable
fresh :: Infer TypeMaybe
fresh = do
    count <- gets freeVarCount
    modify (\st -> st{freeVarCount = count + 1})
    return . TVar . TV $ show count

tfun :: TypeMaybe -> TypeMaybe -> TypeMaybe
tfun a b = TCon $ TCFun a b

tlist :: TypeMaybe -> TypeMaybe
tlist e = TCon $ TCList e

{- | convert an annotation into a type for inference;
an anonymous hole (@_@) is a new type variable each time,
while a named hole (@_name@) is the same type variable throughout its top-level definition
-}
typeToMaybe :: Type -> Infer TypeMaybe
typeToMaybe = \case
    T t -> return (TLit t)
    H HAnon -> fresh
    H (HNamed n) ->
        gets (M.lookup n . holes) >>= \case
            Just t -> return t
            Nothing -> do
                t <- fresh
                modify (\st -> st{holes = M.insert n t (holes st)})
                return t
    TC tc -> TCon <$> traverse typeToMaybe tc
    TLoc _ t -> typeToMaybe t

inferBinding :: Binding -> Infer (Name, TypeMaybe)
inferBinding (Bind n mt) = case mt of
    Just t -> (,) n <$> typeToMaybe t
    Nothing -> do
        t <- fresh
        return (n, t)

{- | a parameter's name and type: a new type variable,
which a constraint gives its annotation (if any), so that type errors can point at the annotation
-}
inferParam :: Binding -> Infer (Name, TypeMaybe)
inferParam bind@(Bind n mt) = do
    t <- fresh
    traverse_ (typeToMaybe >=> constrain (OParam bind) t) mt
    return (n, t)

{- | infer a let-bound value (the expression, and how to infer it), solve its constraints, and generalize it;
returns the bound name, its polytype, and the substitution to apply to the context
-}
inferDefinition :: Binding -> Expr -> Infer TypeMaybe -> Infer (Name, Polytype, Subst)
inferDefinition bind val inferVal = do
    (vid, vidt) <- inferBinding bind
    -- the annotation must be solved with val's constraints before generalizing
    (valt, cs) <- listen $ do
        t <- inferVal
        constrain (ODefinition bind val) vidt t
        return t
    s <- either throwError return $ runSolve cs
    ctx <- asks (applySubst s)
    return (vid, generalize ctx (applySubst s valt), s)

{- | infer a top-level function that may call itself;
inside its own body the function is monomorphic, it is only generalized afterwards.
a function with no parameters is a value, so it cannot refer to itself
-}
inferRecFun :: Name -> [Binding] -> Maybe Type -> Expr -> Infer TypeMaybe
inferRecFun name [] rett body = inferFun name [] rett body
inferRecFun name params rett body = do
    self <- fresh
    -- infer the function body, and allow it to see its own (outer) type, self
    t <- local (M.insert name (ForAll S.empty self)) (inferFun name params rett body)
    constrain (ORecursive name body) self t
    return t

-- | infer a top-level function: params -> ... -> body, with an optional return type
inferFun :: Name -> [Binding] -> Maybe Type -> Expr -> Infer TypeMaybe
inferFun name params rett body = do
    ps <- traverse inferParam params
    let mono = M.fromList [(n, ForAll S.empty t) | (n, t) <- ps]
    bodyt <- local (M.union mono) (infer body)
    (traverse_ (\r -> (typeToMaybe >=> constrain (OAnnot name r body) bodyt) r) rett)
    return $ foldr (tfun . snd) bodyt ps

inferOp :: Operator -> Infer TypeMaybe
inferOp = \case
    OAdd -> intIntToInt
    OSub -> intIntToInt
    OEq -> aaToBool
    ONeq -> aaToBool
    OGt -> intIntToBool
    OGeq -> intIntToBool
    OLt -> intIntToBool
    OLeq -> intIntToBool
    OAnd -> boolBoolToBool
    OOr -> boolBoolToBool
    OCons -> do
        a <- fresh
        return $ tfun a $ tfun (tlist a) (tlist a)
    OAppend -> do
        a <- fresh
        return $ tfun (tlist a) $ tfun (tlist a) (tlist a)
  where
    int = TLit CInt
    bool = TLit CBool
    intIntToInt = return $ tfun int $ tfun int int
    intIntToBool = return $ tfun int $ tfun int bool
    boolBoolToBool = return $ tfun bool $ tfun bool bool
    aaToBool = do
        a <- fresh
        return $ tfun a $ tfun a bool

-- | infer a list, which is the given expression (located, if it was parsed)
inferList :: Expr -> [Expr] -> Infer TypeMaybe
inferList list l = do
    lt <- fresh
    ets <- traverse infer l
    traverse_ (\(e, et) -> constrain (OList list e) lt et) (zip l ets)
    return $ tlist lt

-- | infer the type of an expression
infer :: Expr -> Infer TypeMaybe
infer = \case
    ELit l -> return $ TLit $ case l of
        LInt _ -> CInt
        LBool _ -> CBool
        LChar _ -> CChar
    EVar name -> inferVar Nothing name
    -- a variable keeps its location, in case it is undefined
    ELoc s (EVar name) -> inferVar (Just s) name
    EIf cond tCase fCase -> do
        condT <- infer cond
        tCaseT <- infer tCase
        fCaseT <- infer fCase

        constrain (OIfCond cond) condT $ TLit CBool
        constrain (OIfBranches tCase fCase) tCaseT fCaseT
        return tCaseT
    EAbs bind body -> do
        (param, paramt) <- inferParam bind
        let paramt' = ForAll S.empty paramt
        bodyt <- local (M.insert param paramt') (infer body)
        return $ tfun paramt bodyt
    ELet bind val body -> do
        (vid, valtg, s) <- inferDefinition bind val (infer val)
        local (M.insert vid valtg . applySubst s) (infer body)
    EApp fun arg -> do
        funt <- infer fun
        argt <- infer arg
        rett <- fresh
        constrain (OApp fun arg) funt $ tfun argt rett
        return rett
    EOp op a b -> do
        opt <- inferOp op
        at <- infer a
        bt <- infer b
        rett <- fresh
        constrain (OOp op a b) opt $ tfun at $ tfun bt rett
        return rett
    EList l -> inferList (EList l) l
    -- a list keeps its location, for its constraints' origins
    e@(ELoc _ (EList l)) -> inferList e l
    ELoc _ e -> infer e

-- | the type of a variable in the context, which is at the span (if known)
inferVar :: Maybe Span -> Name -> Infer TypeMaybe
inferVar s name =
    asks (M.lookup name) >>= \case
        Just t -> instantiate t
        Nothing -> throwError $ Undefined name s

-- | generate the constraints of an expression, starting from the given context (eg. the builtins)
runInfer :: Context -> Expr -> Either TypeError (TypeMaybe, FreeVarCount, [Constraint])
runInfer ctx i = do
    (t, st, cs) <- runIdentity $ runExceptT $ runRWST (infer i) ctx initInfer
    return (t, freeVarCount st, cs)

-- | infer the constraints of an expression, solve them, and return its type
typeOf :: Context -> Expr -> Either TypeError TypeMaybe
typeOf ctx e = do
    (t, _, cs) <- runInfer ctx e
    s <- runSolve cs
    return (applySubst s t)

-- | the type of each top-level expression, and the context after the last definition
inferProgram :: [TopExpr] -> Infer ([TypeMaybe], Context)
inferProgram [] = (,) [] <$> ask
inferProgram (top : rest) =
    clearHoles >> case top of
        TELet bind val -> define bind val (infer val)
        TEFun (Bind name rett) params body -> define (Bind name Nothing) body (inferRecFun name params rett body)
        TEExpr e -> do
            (t, cs) <- listen (infer e)
            s <- either throwError return $ runSolve cs
            (\(ts, ctx) -> (applySubst s t : ts, ctx)) <$> inferProgram rest
  where
    define bind val inferVal = do
        (name, t, s) <- inferDefinition bind val inferVal
        local (M.insert name t . applySubst s) (inferProgram rest)
    -- named holes are scoped to a single top-level definition
    clearHoles = modify (\st -> st{holes = M.empty})

typeOfProgram :: Context -> [TopExpr] -> Either TypeError [TypeMaybe]
typeOfProgram ctx prog = fst <$> checkProgram ctx prog

-- | the context after all of a program's definitions, eg. to check another program in
programContext :: Context -> [TopExpr] -> Either TypeError Context
programContext ctx prog = snd <$> checkProgram ctx prog

checkProgram :: Context -> [TopExpr] -> Either TypeError ([TypeMaybe], Context)
checkProgram ctx prog = do
    (r, _, _) <- runIdentity $ runExceptT $ runRWST (inferProgram prog) ctx initInfer
    return r
