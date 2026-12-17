{-# LANGUAGE LambdaCase #-}

module Hmmm.Unify (
    runSolve,
    module Hmmm.TypeError,
) where

import Control.Monad (when)
import Control.Monad.Except
import Control.Monad.Reader
import Control.Monad.State
import Data.Foldable (traverse_)
import qualified Data.IntMap as IM
import Data.List (mapAccumL)
import qualified Data.Map as M
import Data.Maybe (catMaybes)
import qualified Data.Set as S
import Hmmm.TypeError
import Hmmm.Types

-- | the trace of a variable binding
data Bound = Bound
    { boundType :: TypeMaybe
    , boundBy :: Int
    , boundAt :: [Step]
    }

type Bindings = M.Map TypeVar Bound

data SolveCtx = SolveCtx
    { constraints :: IM.IntMap Constraint
    , current :: Int -- index of the current constraint being solved
    , path :: [Step]
    }

{- |
Reader: the constraints, and where solving is up to
State:  the bindings made so far
-}
type Solve a = ReaderT SolveCtx (StateT Bindings (Except TypeError)) a

-- | replace any bound type variables with their bindings, recursively over the whole type
resolve :: Bindings -> TypeMaybe -> TypeMaybe
resolve bs = \case
    t@(TVar v) -> maybe t (resolve bs . boundType) (M.lookup v bs)
    TCon tc -> TCon (resolve bs <$> tc)
    t -> t

{- | step the type to anything which isn't a variable, if possible
ie will not affect @[t1]@ or @Int@
but will affect @t2@, attempting to resolve it

this is minimum amount of expansion necessary for @unify@ to compare the structural equality of two type variables

if comparing @pair t1 t2@ vs @t3 -> t3@, knowing that one is a function and one is a pair
is enough to know that they aren't equal (regardless of how the type variables would expand)
but @t1@ vs @t3 -> t3@ is ambiguous, because @t1@ could be a function, so expand it once
-}
walk :: TypeMaybe -> Solve TypeMaybe
walk = \case
    t@(TVar v) -> gets (M.lookup v) >>= maybe (return t) (walk . boundType)
    t -> return t

unify :: TypeMaybe -> TypeMaybe -> Solve ()
unify a b = do
    a' <- walk a
    b' <- walk b
    case (a', b') of
        _ | a' == b' -> return ()
        (TVar v, t) -> bind v t
        (t, TVar v) -> bind v t
        (TCon t1, TCon t2) -> case (t1, t2) of
            (TCFun in1 out1, TCFun in2 out2) -> at FunArg (unify in1 in2) >> at FunRet (unify out1 out2)
            (TCList e1, TCList e2) -> at ListElem (unify e1 e2)
            (TCPair x1 y1, TCPair x2 y2) -> at PairFst (unify x1 x2) >> at PairSnd (unify y1 y2)
            _ -> mismatch
        _ -> mismatch
  where
    at :: Step -> Solve () -> Solve ()
    at step = local (\ctx -> ctx{path = step : path ctx})
    mismatch = do
        bs <- get
        failWith $ \d p -> Mismatch d p (resolve bs a) (resolve bs b)

bind :: TypeVar -> TypeMaybe -> Solve ()
bind v t = do
    t' <- gets (`resolve` t)
    when (S.member v $ freeTypeVars t') $ failWith (\d p -> InfiniteType d p v t') -- Occurs check
    SolveCtx _ i p <- ask
    modify (M.insert v (Bound t i (reverse p)))

-- | fail with an error, explained by the derivation of where solving is up to
failWith :: (Derivation -> [Step] -> TypeError) -> Solve a
failWith mkErr = do
    cs <- asks constraints
    i <- asks current
    p <- asks (reverse . path)
    bs <- get
    throwError $ mkErr (explain cs bs i p) p

{- | produce the derivation tree which led to the current constraint
each constraint is explained once at each path, so a variable's own binding does not explain itself;
a constraint can appear again at another path, when a different part of it is relevant there
-}
explain :: IM.IntMap Constraint -> Bindings -> Int -> [Step] -> Derivation
explain cs bs i0 p0 = snd $ go Nothing S.empty (i0, p0)
  where
    go g seen (i, p) = (seen'', Derivation g c p vars children)
      where
        c@(Constraint _ a b) = cs IM.! i
        vars = M.fromSet (resolve bs . TVar) (S.filter (`M.member` bs) (freeTypeVars c))
        seen' = S.insert (i, p) seen
        explainAll vs = concatMap splice . catMaybes <$> mapAccumL visit seen' vs
        -- the failing constraint's two sides are explained separately, so a step can explain both
        (seen'', children) = case g of
            Nothing -> (seen', concatMap (snd . explainAll) [relevant p a, relevant p b])
            Just _ -> explainAll (relevant p a ++ relevant p b)
        -- another part of this same constraint is explained directly below it,
        -- unless that part is where a type came from, or this is the failing constraint (whose steps are split by side)
        splice (j, d)
            | j == i && i /= i0 && not (isSource c (derivFocus d)) = derivBecause d
            | otherwise = [d]
    visit seen (v, rest) = case M.lookup v bs of
        Just bd | S.notMember next seen -> case go (Just (Goal v (boundType bd) (resolve bs (TVar v)))) seen next of
            -- a constraint already in the tree is only worth revisiting if it leads somewhere new
            (seen', d)
                | null (derivBecause d) && S.member (fst next) (S.map fst seen) && not (isSource (derivConstraint d) (derivFocus d)) -> (seen', Nothing)
                | otherwise -> (seen', Just (fst next, d))
          where
            next = (boundBy bd, boundAt bd ++ rest)
        _ -> (seen, Nothing)

-- | solve the constraints in order, producing a substitution that solves them all
runSolve :: [Constraint] -> Either TypeError Subst
runSolve cs = runExcept $ do
    let ctx = SolveCtx (IM.fromList (zip [0 ..] cs)) 0 []
    bs <- execStateT (runReaderT solve ctx) M.empty
    return $ M.map (resolve bs . boundType) bs
  where
    solve = traverse_ solveOne (zip [0 ..] cs)
    solveOne (i, Constraint _ a b) = local (\ctx -> ctx{current = i, path = []}) (unify a b)
