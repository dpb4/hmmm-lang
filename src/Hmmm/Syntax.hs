{-# LANGUAGE LambdaCase #-}

-- | the abstract syntax tree shared by every phase
module Hmmm.Syntax (
    Name,
    Expr (..),
    Operator (..),
    Literal (..),
    Binding (..),
    TopExpr (..),
    Span (..),
    spanOf,
    unLocated,
    stripLocations,
    stripBindingLocations,
    usesOf,
) where

import Data.List
import Hmmm.Types

type Name = String

data Binding = Bind Name (Maybe Type) deriving (Eq)

data Expr
    = EVar Name
    | EIf Expr Expr Expr
    | EAbs Binding Expr
    | ELet Binding Expr Expr
    | EApp Expr Expr
    | EOp Operator Expr Expr
    | ELit Literal
    | EList (List Expr)
    | ELoc Span Expr -- an expression's location
    deriving (Eq)

spanOf :: Expr -> Maybe Span
spanOf (ELoc s _) = Just s
spanOf _ = Nothing

-- | the expression without its outermost locations
unLocated :: Expr -> Expr
unLocated (ELoc _ e) = unLocated e
unLocated e = e

stripLocations :: Expr -> Expr
stripLocations = \case
    ELoc _ e -> stripLocations e
    EIf c a b -> EIf (stripLocations c) (stripLocations a) (stripLocations b)
    EAbs p b -> EAbs (stripBindingLocations p) (stripLocations b)
    ELet i v b -> ELet (stripBindingLocations i) (stripLocations v) (stripLocations b)
    EApp f a -> EApp (stripLocations f) (stripLocations a)
    EOp o a b -> EOp o (stripLocations a) (stripLocations b)
    EList l -> EList (map stripLocations l)
    e -> e

usesOf :: Name -> Expr -> [Span]
usesOf n = \case
    ELoc s (EVar m) | m == n -> [s]
    ELoc _ e -> usesOf n e
    EIf c a b -> concatMap (usesOf n) [c, a, b]
    EAbs (Bind m _) b
        | m == n -> []
        | otherwise -> usesOf n b
    ELet (Bind m _) v b -> usesOf n v ++ (if m == n then [] else usesOf n b)
    EApp f a -> usesOf n f ++ usesOf n a
    EOp _ a b -> usesOf n a ++ usesOf n b
    EList l -> concatMap (usesOf n) l
    _ -> []

stripBindingLocations :: Binding -> Binding
stripBindingLocations (Bind n t) = Bind n (stripTypeLocations <$> t)

data Operator
    = OAdd
    | OSub
    | OEq
    | ONeq
    | OGt
    | OGeq
    | OLt
    | OLeq
    | OAnd
    | OOr
    | OCons
    | OAppend
    deriving (Eq)

instance Show Operator where
    show OAdd = "+"
    show OSub = "-"
    show OEq = "=="
    show ONeq = "/="
    show OGt = ">"
    show OGeq = ">="
    show OLt = "<"
    show OLeq = "<="
    show OAnd = "and"
    show OOr = "or"
    show OCons = "++"
    show OAppend = "+++"

instance Show Binding where
    show (Bind n (Just t)) = n ++ ": " ++ show t
    show (Bind n (Nothing)) = n

instance Show Expr where
    show e = case e of
        EVar n -> n
        EIf c a b -> "if " ++ show c ++ " then " ++ show a ++ " else " ++ show b
        EAbs p b -> "λ" ++ show p ++ " -> " ++ show b
        ELet i v b -> "let " ++ show i ++ " = " ++ show v ++ " in " ++ show b
        EApp f a -> show f ++ "(" ++ show a ++ ")"
        EOp o a b -> show a ++ " " ++ show o ++ " " ++ show b
        ELit l -> show l
        EList l -> show l
        ELoc _ l -> show l

{- | a literal value as written in source code;
string literals are parsed into lists of chars, so they have no literal of their own
-}
data Literal
    = LInt Integer
    | LBool Bool
    | LChar Char
    deriving (Eq)

-- | literals show as they are written in source code
instance Show Literal where
    show (LInt i) = show i
    show (LBool True) = "true"
    show (LBool False) = "false"
    show (LChar c) = show c

data TopExpr
    = TEFun Binding (List Binding) Expr
    | TELet Binding Expr
    | TEExpr Expr
    deriving (Show, Eq)
