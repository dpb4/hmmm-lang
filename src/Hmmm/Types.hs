{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE LambdaCase #-}

-- | type representations and substitutions, shared by inference and unification
module Hmmm.Types (
    ConcreteType (..),
    Hole (..),
    TypeVar (..),
    TypeMaybe (..),
    TypeConstructor (..),
    Type (..),
    Span (..),
    typeSpan,
    stripTypeLocations,
    Polytype (..),
    Subst,
    Substitutable (..),
    compose,
) where

import qualified Data.Map as M
import qualified Data.Set as S

-- | a primitive type
data ConcreteType = CInt | CBool | CChar deriving (Eq)

data Hole = HAnon | HNamed String deriving (Eq)

{- | type constructors to make primitive types into more interesting ones
includes function, lists, and pairs
-}
data TypeConstructor t
    = TCFun t t
    | TCList t
    | TCPair t t
    deriving (Eq, Functor, Foldable, Traversable)

data Type
    = T ConcreteType
    | H Hole
    | TC (TypeConstructor Type)
    | TLoc Span Type
    deriving (Eq)

{- | a region of source code as (line, column), both from 1:
from the start of its first token to just past its last, including any whitespace and comments after it
-}
data Span = Span (Int, Int) (Int, Int) deriving (Eq, Show)

-- | the total span from the start of one to the end of the other
instance Semigroup Span where
    Span start _ <> Span _ end = Span start end

typeSpan :: Type -> Maybe Span
typeSpan (TLoc s _) = Just s
typeSpan _ = Nothing

stripTypeLocations :: Type -> Type
stripTypeLocations = \case
    TLoc _ t -> stripTypeLocations t
    TC tc -> TC (stripTypeLocations <$> tc)
    t -> t

instance Show ConcreteType where
    show CInt = "Int"
    show CBool = "Bool"
    show CChar = "Char"

instance Show Hole where
    show HAnon = "_"
    show (HNamed h) = h

instance Show Type where
    showsPrec _ (T c) = shows c
    showsPrec _ (H h) = shows h
    showsPrec d (TC t) = showsPrec d t
    showsPrec d (TLoc _ t) = showsPrec d t

{- | types are shown with only the parentheses they need:
@->@ is right-associative and binds loosest, so only a function on its left is parenthesized;
the arguments of a constructor like @List@ or @Pair@ are parenthesized unless they are atoms
eg. @(Int -> Int) -> List (List Int)@
-}
instance (Show t) => Show (TypeConstructor t) where
    showsPrec d = \case
        TCFun a b -> showParen (d > funPrec) $ showsPrec (funPrec + 1) a . showString " -> " . showsPrec funPrec b
        TCList t -> showParen (d > appPrec) $ showString "List " . showsPrec (appPrec + 1) t
        TCPair a b -> showParen (d > appPrec) $ showString "Pair " . showsPrec (appPrec + 1) a . showString " " . showsPrec (appPrec + 1) b
      where
        funPrec = 0
        appPrec = 1

newtype TypeVar = TV String deriving (Eq, Ord)

instance Show TypeVar where
    show (TV n) = "t" ++ n

{- | TypeMaybe (aka Monotype) is one of:
TLit ConcreteType         - a known primitive type
TVar TypeVar              - an unknown type
TFun TypeMaybe TypeMaybe  - a type constructed of other types (eg. List Int)

Distinguished from Type, which is a TypeMaybe but without any unknown types
-}
data TypeMaybe
    = TLit ConcreteType
    | TVar TypeVar
    | TCon (TypeConstructor TypeMaybe)
    deriving (Eq)

instance Show TypeMaybe where
    showsPrec _ (TLit ct) = shows ct
    showsPrec _ (TVar tv) = shows tv
    showsPrec d (TCon t) = showsPrec d t

-- | a Polytype is a type with 0 or more universally quantified Type variables
data Polytype = ForAll (S.Set TypeVar) TypeMaybe

instance Show Polytype where
    show (ForAll qvs t) = "∀ " ++ show qvs ++ ", " ++ show t

{- | a map of type vars to actual assigned types
this can be applied to any Substitutable
-}
type Subst = M.Map TypeVar TypeMaybe

-- | an object to which substitutions can be applied, and which may have free type variables
class Substitutable a where
    applySubst :: Subst -> a -> a
    freeTypeVars :: a -> S.Set TypeVar

instance (Substitutable t) => Substitutable (TypeConstructor t) where
    applySubst s t = case t of
        TCFun i o -> TCFun i' o'
          where
            i' = (applySubst s i)
            o' = (applySubst s o)
        TCList e -> TCList $ applySubst s e
        TCPair a b -> TCPair a' b'
          where
            a' = (applySubst s a)
            b' = (applySubst s b)

    freeTypeVars t = case t of
        TCFun i o -> S.union i' o'
          where
            i' = (freeTypeVars i)
            o' = (freeTypeVars o)
        TCList e -> freeTypeVars e
        TCPair a b -> S.union a' b'
          where
            a' = (freeTypeVars a)
            b' = (freeTypeVars b)

instance Substitutable TypeMaybe where
    applySubst s t = case t of
        l@(TLit _) -> l
        tv@(TVar v) -> M.findWithDefault tv v s
        TCon tc -> TCon $ applySubst s tc

    freeTypeVars t = case t of
        TLit _ -> S.empty
        TVar v -> S.singleton v
        TCon tc -> freeTypeVars tc

instance Substitutable Polytype where
    applySubst s (ForAll qvs t) = ForAll qvs $ applySubst unquantified t
      where
        unquantified = (foldr M.delete s qvs)
    freeTypeVars (ForAll qvs t) = S.difference (freeTypeVars t) qvs

instance (Substitutable a) => Substitutable [a] where
    applySubst s = map (applySubst s)
    freeTypeVars l = foldr (S.union . freeTypeVars) S.empty l

instance (Substitutable a) => Substitutable (M.Map k a) where
    applySubst s = M.map (applySubst s)
    freeTypeVars = freeTypeVars . M.elems

-- | compose s1 s2 applies s2 first, then s1
compose :: Subst -> Subst -> Subst
compose s1 s2 = M.map (applySubst s1) s2 `M.union` s1
