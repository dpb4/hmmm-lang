{-# LANGUAGE LambdaCase #-}

module Hmmm.TypeError (
    Origin (..),
    Constraint (..),
    Step (..),
    Derivation (..),
    Goal (..),
    TypeError (..),
    Detail (..),
    renderTypeError,
    relevant,
    isSource,
) where

import Data.Char (isSpace)
import Data.List (dropWhileEnd, intercalate, mapAccumL)
import qualified Data.Set as S
import Hmmm.Syntax
import Hmmm.Types

-- the reason a constraint was generated
data Origin
    = OApp Expr Expr -- function applied to an argument
    | OIfCond Expr
    | OIfBranches Expr Expr
    | OOp Operator Expr Expr
    | OList Expr Expr -- an element of the list agrees with the list's element type
    | OAnnot Name Type Expr -- a function's body agrees with its return type annotation
    | OParam Binding -- a parameter has its annotated type
    | ORecursive Name Expr -- a recursive function's uses in its body agree with its definition
    | ODefinition Binding Expr -- a let-bound name has the type of its value
    deriving (Eq)

instance Show Origin where
    show = describe []

data Constraint = Constraint Origin TypeMaybe TypeMaybe deriving (Eq)

instance Show Constraint where
    show (Constraint _ a b) = show a ++ " ~ " ++ show b

instance Substitutable Constraint where
    applySubst s (Constraint o t1 t2) = Constraint o t1' t2'
      where
        t1' = applySubst s t1
        t2' = applySubst s t2
    freeTypeVars (Constraint _ t1 t2) = S.union tvs1 tvs2
      where
        tvs1 = freeTypeVars t1
        tvs2 = freeTypeVars t2

{- | one step down into a type; a list of steps is a path to a part of a type
not required, but this allows for a lot of pruning in the derivation
-}
data Step = FunArg | FunRet | ListElem | PairFst | PairSnd deriving (Eq, Ord, Show)

describeStep :: Step -> String
describeStep = \case
    FunArg -> "the argument of a function"
    FunRet -> "the result of a function"
    ListElem -> "the elements of a list"
    PairFst -> "the first component of a pair"
    PairSnd -> "the second component of a pair"

-- | one step of a derivation
data Derivation = Derivation
    { derivGoal :: Maybe Goal
    -- ^ the variable this step explains (except at the failing constraint)
    , derivConstraint :: Constraint
    -- ^ the constraint that gave the variable its type
    , derivFocus :: [Step]
    -- ^ the part of the constraint's types that matters here
    , derivResolved :: Subst
    -- ^ what the constraint's variables had resolved to when solving failed
    , derivBecause :: [Derivation]
    -- ^ the steps explaining the constraint's types
    }
    deriving (Eq)

-- | what a variable was bound to, and what that resolved to when solving failed
data Goal = Goal TypeVar TypeMaybe TypeMaybe deriving (Eq)

data TypeError
    = Mismatch Derivation [Step] TypeMaybe TypeMaybe
    | InfiniteType Derivation [Step] TypeVar TypeMaybe
    | Undefined Name (Maybe Span)
    deriving (Eq)

-- | the full derivation
instance Show TypeError where
    show = \case
        Undefined n _ -> "undefined variable " ++ n
        err -> intercalate "\n" $ headline err : drawDerivation [] (derivationOf err)

-- | the amount of detail to report in a type error
data Detail = Brief | Verbose deriving (Eq)

-- | report a type error in a program, quoting the program's source
renderTypeError :: Detail -> String -> TypeError -> String
renderTypeError detail source err = intercalate "\n" $ case err of
    Undefined n s -> [locate s ++ "undefined variable " ++ n]
    Mismatch d p a b -> summary d ++ side a (left d) d ++ side b (right d) d ++ full d
      where
        left (Derivation _ (Constraint _ l _) _ _ _) = l
        right (Derivation _ (Constraint _ _ r) _ _ _) = r
        side clash sideType root = case filter (onSide (map fst (relevant p sideType))) (derivBecause root) of
            [] -> []
            ks -> ("  " ++ show clash ++ ", because:") : steps src ks
    InfiniteType d _ _ _ -> summary d ++ because (derivBecause d) ++ full d
      where
        because [] = []
        because ks = "  because:" : steps src ks
  where
    src = lines source
    summary (Derivation _ c@(Constraint o _ _) _ s _) =
        (locate (originSpan o) ++ headline err) : ("  " ++ requirement o) : columns [(sp, pad l ++ " : " ++ show (applySubst s t)) | (l, sp, t) <- ts]
      where
        ts = terms src c
        width = maximum (0 : map (\(l, _, _) -> length l) ts)
        pad l = l ++ replicate (width - length l) ' '
    onSide vs k = maybe False (\(Goal v _ _) -> v `elem` vs) (derivGoal k)
    full d
        | detail == Verbose = "" : "complete derivation:" : drawDerivation src d
        | otherwise = []
    locate = maybe "" ((++ ": ") . showSpan)

headline :: TypeError -> String
headline = \case
    Mismatch _ p a b -> "cannot match " ++ show a ++ " with " ++ show b ++ inPath p
    InfiniteType _ p v t -> "infinite type " ++ show v ++ " ~ " ++ show t ++ inPath p
    Undefined n _ -> "undefined variable " ++ n
  where
    inPath p = concatMap ((", in " ++) . describeStep) (reverse p)

derivationOf :: TypeError -> Derivation
derivationOf = \case
    Mismatch d _ _ _ -> d
    InfiniteType d _ _ _ -> d
    Undefined _ _ -> error "an undefined variable has no derivation"

steps :: [String] -> [Derivation] -> [String]
steps src = columns . snd . listed [] 0
  where
    listed shown depth ds = concat <$> mapAccumL (\sh d -> one sh depth d) shown ds
    one shown depth (Derivation _ c@(Constraint o _ _) _ _ ds)
        | c `elem` shown = listed shown depth ds
        | otherwise = ((originSpan o, replicate (2 * depth) ' ' ++ describe src o) :) <$> listed (c : shown) (depth + 1) ds

-- | lines with a column of locations before them, lined up
columns :: [(Maybe Span, String)] -> [String]
columns ls = ["    " ++ pad (maybe "" showSpan sp) ++ l | (sp, l) <- ls]
  where
    width = maximum (0 : map (length . maybe "" showSpan . fst) ls)
    pad s = s ++ replicate (width - length s + 2) ' '

{- | each step's goal, and the constraint that reached it,
then the terms of that constraint with their types, above the steps that explain those types
repeat constraints are only named but not fully shown
-}
drawDerivation :: [String] -> Derivation -> [String]
drawDerivation src = snd . draw []
  where
    draw drawn (Derivation g c _ s ds) = (drawn', zipWith (++) ("" : repeat detail) explained ++ concat kids)
      where
        explained
            | c `elem` drawn = [heading g c ++ ", as above: " ++ show c]
            | otherwise = (heading g c ++ ": " ++ show c) : labelled src c s
        -- indent the terms, continuing the line down to the children if there are any
        detail = if null ds then "      " else "│     "
        (drawn', kids) = mapAccumL child (c : drawn) (zip (map (== length ds) [1 ..]) ds)
        child dr (isLast, d) = branch isLast <$> draw dr d
    branch isLast = zipWith (++) (if isLast then "└ " : repeat "  " else "├ " : repeat "│ ")

heading :: Maybe Goal -> Constraint -> String
heading Nothing (Constraint o _ _) = requirement o
heading (Just (Goal v t t')) (Constraint o _ _) = show v ++ " = " ++ show t ++ resolvedTo ++ " by " ++ rule o
  where
    resolvedTo = if t == t' then "" else " = " ++ show t'

-- | each term of a constraint with its type resolution
labelled :: [String] -> Constraint -> Subst -> [String]
labelled src c s = [pad l ++ " : " ++ typed t | (l, _, t) <- ts]
  where
    ts = terms src c
    width = maximum (0 : map (\(l, _, _) -> length l) ts)
    pad l = l ++ replicate (width - length l) ' '
    typed t
        | applySubst s t == t = show t
        | otherwise = show t ++ " = " ++ show (applySubst s t)

-- | the terms relevant to a constraint and their types therein
terms :: [String] -> Constraint -> [(String, Maybe Span, TypeMaybe)]
terms src (Constraint o l r) = case (o, r) of
    (OApp f a, TCon (TCFun argt _)) -> [code f l, code a argt]
    (OIfCond cond, _) -> [code cond l]
    (OIfBranches a b, _) -> [code a l, code b r]
    (OOp op a b, TCon (TCFun at (TCon (TCFun bt _)))) -> [("`" ++ show op ++ "`", Nothing, l), code a at, code b bt]
    (OList xs x, _) -> [("the elements of " ++ quote src xs, spanOf xs, l), code x r]
    (OAnnot _ t body, _) -> [code body l, ("the annotation " ++ quoteType src t, typeSpan t, r)]
    (OParam (Bind n t), _) -> [("`" ++ n ++ "`", Nothing, l), ("the annotation " ++ maybe "" (quoteType src) t, t >>= typeSpan, r)]
    (ORecursive n body, _) -> [("`" ++ n ++ "`, as used in its body", firstUse n body, l), ("`" ++ n ++ "`, as defined", spanOf body, r)]
    (ODefinition b@(Bind _ t) val, _) -> [("`" ++ show b ++ "`", t >>= typeSpan, l), code val r]
    _ -> []
  where
    code e t = (quote src e, spanOf e, t)

describe :: [String] -> Origin -> String
describe src = \case
    OApp f a -> quote src f ++ " is applied to " ++ quote src a
    OIfCond c -> quote src c ++ " is used as the condition of an if"
    OIfBranches a b -> "the branches " ++ quote src a ++ " and " ++ quote src b ++ " of an if have the same type"
    OOp op a b -> quote src (spanned (EOp op) a b) ++ " uses " ++ show op
    OList l x -> quote src x ++ " is an element of " ++ quote src l
    OAnnot n t _ -> n ++ " is annotated with " ++ quoteType src t
    OParam (Bind n t) -> "`" ++ n ++ "` is annotated with " ++ maybe "" (quoteType src) t
    ORecursive n _ -> "the recursive uses of `" ++ n ++ "` agree with its definition"
    ODefinition b _ -> "by the definition `" ++ show b ++ "`"
  where
    spanned f a b = maybe id ELoc ((<>) <$> spanOf a <*> spanOf b) (f a b)

requirement :: Origin -> String
requirement = \case
    OApp _ _ -> "a function must accept its argument"
    OIfCond _ -> "the condition of an if must be a Bool"
    OIfBranches _ _ -> "the branches of an if must have the same type"
    OOp op _ _ -> "the operands of " ++ show op ++ " must have the types it accepts"
    OList _ _ -> "the elements of a list must have the same type"
    OAnnot n _ _ -> n ++ " must match its annotation"
    OParam (Bind n _) -> n ++ " must have its annotated type"
    ORecursive n _ -> "the recursive uses of " ++ n ++ " must match its definition"
    ODefinition (Bind n _) _ -> n ++ " must have the type of its value"

rule :: Origin -> String
rule = \case
    OApp _ _ -> "function application"
    OIfCond _ -> "the condition of an if"
    OIfBranches _ _ -> "the branches of an if"
    OOp op _ _ -> "the operator " ++ show op
    OList _ _ -> "the elements of a list"
    OAnnot n _ _ -> "the annotation on " ++ n
    OParam (Bind n _) -> "the annotation on the parameter " ++ n
    ORecursive n _ -> "the recursion of " ++ n
    ODefinition (Bind n _) _ -> "the definition of " ++ n

-- | where in the source an origin is
originSpan :: Origin -> Maybe Span
originSpan = \case
    OApp f a -> (<>) <$> spanOf f <*> spanOf a
    OIfCond c -> spanOf c
    OIfBranches a b -> (<>) <$> spanOf a <*> spanOf b
    OOp _ a b -> (<>) <$> spanOf a <*> spanOf b
    OList _ x -> spanOf x
    OAnnot _ t _ -> typeSpan t
    ODefinition (Bind _ t) val -> maybe (spanOf val) Just (t >>= typeSpan)
    OParam (Bind _ t) -> t >>= typeSpan
    ORecursive n body -> maybe (spanOf body) Just (firstUse n body)

firstUse :: Name -> Expr -> Maybe Span
firstUse n body = case usesOf n body of
    s : _ -> Just s
    [] -> Nothing

showSpan :: Span -> String
showSpan (Span (l, c) _) = show l ++ ":" ++ show c

-- | an expression as it was written in the source, or printed if its source is unknown
quote :: [String] -> Expr -> String
quote src e = "`" ++ maybe (show e) id (spanOf e >>= excerpt src) ++ "`"

-- | a type annotation as it was written in the source, or printed if its source is unknown
quoteType :: [String] -> Type -> String
quoteType src t = "`" ++ maybe (show t) id (typeSpan t >>= excerpt src) ++ "`"

excerpt :: [String] -> Span -> Maybe String
excerpt src (Span (l1, c1) (l2, c2)) = case map (dropWhileEnd isSpace . stripComment) (zipWith cut [l1 .. l2] (drop (l1 - 1) src)) of
    first : rest | l1 >= 1 -> Just $ first ++ (if all (all isSpace) rest then "" else " …")
    _ -> Nothing
  where
    cut n line = (if n == l1 then drop (c1 - 1) else id) (if n == l2 then take (c2 - 1) line else line)

stripComment :: String -> String
stripComment = \case
    [] -> []
    '-' : '-' : _ -> []
    q : rest | q `elem` "'\"" -> q : literal q rest
    c : rest -> c : stripComment rest
  where
    literal q = \case
        '\\' : c : rest -> '\\' : c : literal q rest
        c : rest | c == q -> c : stripComment rest
        c : rest -> c : literal q rest
        [] -> []

-- | produce the variables that could have influenced the type at the given path, along with whatever path remains
relevant :: [Step] -> TypeMaybe -> [(TypeVar, [Step])]
relevant p (TVar v) = [(v, p)]
relevant [] t = [(v, []) | v <- S.toList (freeTypeVars t)]
relevant (step : p) (TCon tc) = case (step, tc) of
    (FunArg, TCFun a _) -> relevant p a
    (FunRet, TCFun _ b) -> relevant p b
    (ListElem, TCList e) -> relevant p e
    (PairFst, TCPair a _) -> relevant p a
    (PairSnd, TCPair _ b) -> relevant p b
    _ -> []
relevant _ _ = [] -- a literal: nothing to follow

{- | whether a constraint itself gives the part of its types at the path, eg. a literal or an operator's type,
rather than taking it from a variable; such a constraint is where a type came from
-}
isSource :: Constraint -> [Step] -> Bool
isSource (Constraint _ a b) p = given p a || given p b
  where
    given _ (TVar _) = False
    given [] _ = True
    given (step : q) (TCon tc) = case (step, tc) of
        (FunArg, TCFun x _) -> given q x
        (FunRet, TCFun _ y) -> given q y
        (ListElem, TCList e) -> given q e
        (PairFst, TCPair x _) -> given q x
        (PairSnd, TCPair _ y) -> given q y
        _ -> False
    given _ _ = False
