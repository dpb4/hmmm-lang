module Hmmm.BuiltinsSpec (builtinTests) where

import qualified Data.Map as M
import Helpers
import Hmmm.Builtins
import Hmmm.Eval
import Hmmm.Infer
import Hmmm.Syntax
import Hmmm.Types
import Test.Tasty
import Test.Tasty.HUnit

-- | type check and evaluate an expression with the builtins in scope
runs :: Expr -> TypeMaybe -> Value -> Assertion
runs e t v = do
    typeOf builtinTypes e @?= Right t
    runEval builtinEnv e @?= Right v

-- | type checks with the builtins in scope, but fails at runtime
failsAtRuntime :: Expr -> Assertion
failsAtRuntime e = do
    assertBool ("should type check: " ++ show e) (isRight' (typeOf builtinTypes e))
    assertLeft "should fail at runtime" (runEval builtinEnv e)
  where
    isRight' = either (const False) (const True)

typeError :: Expr -> Assertion
typeError e = assertLeft (show e ++ " should not type check") (typeOf builtinTypes e)

lit :: Integer -> Expr
lit = ELit . LInt

ints :: [Integer] -> Expr
ints = EList . map lit

vints :: [Integer] -> Value
vints = VList . map VInt

call :: Name -> [Expr] -> Expr
call f = foldl EApp (EVar f)

lam :: Name -> Expr -> Expr
lam = EAbs . (`Bind` Nothing)

true, false :: Expr
true = ELit (LBool True)
false = ELit (LBool False)

-- | @pair a b@
mkPair :: Expr -> Expr -> Expr
mkPair a b = call "pair" [a, b]

builtinTests :: TestTree
builtinTests =
    testGroup
        "BUILTINS"
        [ testGroup
            "Table"
            [ testCase "names are unique" $
                let names = [n | (n, _, _) <- builtins]
                 in M.size (M.fromList (zip names names)) @?= length names
            , testCase "every builtin has a type and an implementation" $
                M.keys builtinTypes @?= M.keys builtinEnv
            , testCase "builtin types are fully generalized" $
                mapM_
                    (\(n, t) -> assertBool (n ++ " has free type variables") (null (freeTypeVars t)))
                    (M.toList builtinTypes)
            , testCase "builtins are values that show by name" $
                fmap show (runEval builtinEnv (EVar "head")) @?= Right "<builtin head>"
            ]
        , testGroup
            "head"
            [ testCase "head [1, 2]" $ runs (call "head" [ints [1, 2]]) int (VInt 1)
            , testCase "head of a string is a Char" $
                runs (call "head" [strLit "ab"]) char (VChar 'a')
            , testCase "head of an empty list fails at runtime" $ failsAtRuntime (call "head" [ints []])
            , testCase "head of a non-list fails to type check" $ typeError (call "head" [lit 1])
            ]
        , testGroup
            "tail"
            [ testCase "tail [1, 2, 3]" $ runs (call "tail" [ints [1, 2, 3]]) (list int) (vints [2, 3])
            , testCase "tail of a singleton is empty" $ runs (call "tail" [ints [1]]) (list int) (vints [])
            , testCase "tail of a string is a string" $
                runs (call "tail" [strLit "ab"]) str (VList [VChar 'b'])
            , testCase "tail of an empty list fails at runtime" $ failsAtRuntime (call "tail" [ints []])
            , testCase "tail of a non-list fails to type check" $ typeError (call "tail" [lit 1])
            ]
        , testGroup
            "empty?"
            [ testCase "empty? []" $
                -- the element type is unconstrained, so check the evaluation only
                runEval builtinEnv (call "empty?" [ints []]) @?= Right (VBool True)
            , testCase "empty? [1]" $ runs (call "empty?" [ints [1]]) bool (VBool False)
            , testCase "empty? \"\"" $ runEval builtinEnv (call "empty?" [strLit ""]) @?= Right (VBool True)
            , testCase "empty? of a non-list fails to type check" $ typeError (call "empty?" [lit 1])
            ]
        , testGroup
            "Pairs"
            [ testCase "pair 1 true" $ runs (mkPair (lit 1) true) (pair int bool) (VPair (VInt 1) (VBool True))
            , testCase "first (pair 1 true)" $ runs (call "first" [mkPair (lit 1) true]) int (VInt 1)
            , testCase "second (pair 1 true)" $ runs (call "second" [mkPair (lit 1) true]) bool (VBool True)
            , testCase "components can be lists and strings" $
                runs (mkPair (strLit "a") (ints [1])) (pair str (list int)) (VPair (VList [VChar 'a']) (vints [1]))
            , testCase "nested pairs" $
                -- first (second (pair 1 (pair 'a' true)))
                runs
                    (call "first" [call "second" [mkPair (lit 1) (mkPair (ELit (LChar 'a')) true)]])
                    char
                    (VChar 'a')
            , testCase "pair is curried" $
                case typeOf builtinTypes (call "pair" [lit 1]) of
                    Right (TCon (TCFun (TVar b) (TCon (TCPair a (TVar b'))))) -> do
                        a @?= int
                        b @?= b'
                    other -> assertFailure $ "expected b -> Pair Int b, got " ++ show other
            , testCase "a partially applied pair can be finished later" $
                -- let p1 = pair 1 in second (p1 true)
                runs
                    (ELet (Bind "p1" Nothing) (call "pair" [lit 1]) (call "second" [EApp (EVar "p1") true]))
                    bool
                    (VBool True)
            , testCase "first : Pair a b -> a" $
                case typeOf builtinTypes (EVar "first") of
                    Right (TCon (TCFun (TCon (TCPair (TVar a) (TVar b))) (TVar r))) -> do
                        r @?= a
                        assertBool "the components are independent" (a /= b)
                    other -> assertFailure $ "expected Pair a b -> a, got " ++ show other
            , testCase "second : Pair a b -> b" $
                case typeOf builtinTypes (EVar "second") of
                    Right (TCon (TCFun (TCon (TCPair (TVar a) (TVar b))) (TVar r))) -> do
                        r @?= b
                        assertBool "the components are independent" (a /= b)
                    other -> assertFailure $ "expected Pair a b -> b, got " ++ show other
            , testCase "first of a non-pair fails to type check" $ do
                typeError (call "first" [lit 1])
                typeError (call "first" [ints [1, 2]])
            , testCase "second of a non-pair fails to type check" $ typeError (call "second" [lit 1])
            , testCase "using a component at the wrong type fails" $
                -- first (pair 1 true) + 1 is fine, second (pair 1 true) + 1 is not
                typeError (EOp OAdd (call "second" [mkPair (lit 1) true]) (lit 1))
            , testCase "a list of pairs" $
                runs
                    (EList [mkPair (lit 1) true, mkPair (lit 2) false])
                    (list (pair int bool))
                    (VList [VPair (VInt 1) (VBool True), VPair (VInt 2) (VBool False)])
            , testCase "a list of pairs must agree on both components" $
                typeError (EList [mkPair (lit 1) true, mkPair true (lit 1)])
            , testCase "a lambda over a pair is inferred" $
                -- \p -> first p + second p
                typeOf builtinTypes (lam "p" (EOp OAdd (call "first" [EVar "p"]) (call "second" [EVar "p"])))
                    @?= Right (pair int int ~> int)
            , testCase "applying a lambda to a pair" $
                -- (\p -> if second p then first p else 0) (pair 1 true)
                runs
                    (EApp (lam "p" (EIf (call "second" [EVar "p"]) (call "first" [EVar "p"]) (lit 0))) (mkPair (lit 1) true))
                    int
                    (VInt 1)
            , testCase "pairs with equal components are equal" $ do
                runs (EOp OEq (mkPair (lit 1) true) (mkPair (lit 1) true)) bool (VBool True)
                runs (EOp OEq (mkPair (strLit "ab") (ints [1])) (mkPair (strLit "ab") (ints [1]))) bool (VBool True)
            , testCase "pairs differing in either component are unequal" $ do
                runs (EOp OEq (mkPair (lit 1) true) (mkPair (lit 2) true)) bool (VBool False)
                runs (EOp OEq (mkPair (lit 1) true) (mkPair (lit 1) false)) bool (VBool False)
                runs (EOp ONeq (mkPair (lit 1) true) (mkPair (lit 1) false)) bool (VBool True)
            , testCase "nested pairs are compared element-wise" $
                runs
                    (EOp OEq (mkPair (lit 1) (mkPair true (strLit "a"))) (mkPair (lit 1) (mkPair true (strLit "a"))))
                    bool
                    (VBool True)
            , testCase "pairs of different types cannot be compared" $
                typeError (EOp OEq (mkPair (lit 1) true) (mkPair true (lit 1)))
            , testCase "annotated pair definitions" $ do
                -- let p: Pair Int Bool = pair 1 true; first p
                let prog t v =
                        [ TELet (Bind "p" (Just t)) v
                        , TEExpr (call "first" [EVar "p"])
                        ]
                    annot = TC (TCPair (T CInt) (T CBool))
                typeOfProgram builtinTypes (prog annot (mkPair (lit 1) true)) @?= Right [int]
                runEvalProgram builtinEnv (prog annot (mkPair (lit 1) true)) @?= Right [VInt 1]
                assertLeft "pair true 1 is not a Pair Int Bool" (typeOfProgram builtinTypes (prog annot (mkPair true (lit 1))))
            , testCase "a polymorphic swap" $ do
                -- let swap (p) = pair (second p) (first p)
                -- swap (pair 1 true); swap (pair "a" 'b')
                let prog =
                        [ TEFun
                            (Bind "swap" Nothing)
                            [Bind "p" Nothing]
                            (mkPair (call "second" [EVar "p"]) (call "first" [EVar "p"]))
                        , TEExpr (call "swap" [mkPair (lit 1) true])
                        , TEExpr (call "swap" [mkPair (strLit "a") (ELit (LChar 'b'))])
                        ]
                typeOfProgram builtinTypes prog @?= Right [pair bool int, pair char str]
                runEvalProgram builtinEnv prog
                    @?= Right [VPair (VBool True) (VInt 1), VPair (VChar 'b') (VList [VChar 'a'])]
            , testCase "pair builtins show by name" $ do
                fmap show (runEval builtinEnv (EVar "pair")) @?= Right "<builtin pair>"
                fmap show (runEval builtinEnv (EVar "first")) @?= Right "<builtin first>"
            ]
        , testGroup
            "As values"
            [ testCase "builtins are polymorphic" $
                -- if empty? "a" then 0 else head [1]
                runs (EIf (call "empty?" [strLit "a"]) (lit 0) (call "head" [ints [1]])) int (VInt 1)
            , testCase "builtins compose" $
                -- head (tail [1, 2, 3])
                runs (call "head" [call "tail" [ints [1, 2, 3]]]) int (VInt 2)
            , testCase "a builtin can be passed as an argument" $
                -- (\f -> f [1, 2]) head
                runs (EApp (lam "f" (EApp (EVar "f") (ints [1, 2]))) (EVar "head")) int (VInt 1)
            , testCase "a builtin can be let-bound and used at two types" $
                -- let h = head in if h [true] then h [1] else 0
                runs
                    ( ELet
                        (Bind "h" Nothing)
                        (EVar "head")
                        (EIf (EApp (EVar "h") (EList [ELit (LBool True)])) (EApp (EVar "h") (ints [1])) (lit 0))
                    )
                    int
                    (VInt 1)
            , testCase "a builtin can be shadowed" $
                -- let head = \x -> 0 in head 1
                runs (ELet (Bind "head" Nothing) (lam "x" (lit 0)) (call "head" [lit 1])) int (VInt 0)
            , testCase "a builtin's type is that of a function" $
                case typeOf builtinTypes (EVar "tail") of
                    Right (TCon (TCFun (TCon (TCList (TVar a))) (TCon (TCList (TVar a'))))) -> a @?= a'
                    other -> assertFailure $ "expected List a -> List a, got " ++ show other
            , testCase "builtins are never equal, even to themselves" $
                runEval builtinEnv (EOp OEq (EVar "head") (EVar "head")) @?= Right (VBool False)
            , testCase "builtins are available in programs" $ do
                -- let second (xs) = head (tail xs); second "abc"
                let prog =
                        [ TEFun (Bind "second" Nothing) [Bind "xs" Nothing] (call "head" [call "tail" [EVar "xs"]])
                        , TEExpr (call "second" [strLit "abc"])
                        ]
                typeOfProgram builtinTypes prog @?= Right [char]
                runEvalProgram builtinEnv prog @?= Right [VChar 'b']
            , testCase "recursive functions over lists" $ do
                -- let length (xs) = if empty? xs then 0 else 1 + length (tail xs)
                -- let map (f, xs) = if empty? xs then [] else f (head xs) ++ map f (tail xs)
                -- length "abc"; map (\x -> x + 1) [1, 2, 3]; map length ["a", "", "bc"]
                let prog =
                        [ TEFun
                            (Bind "length" Nothing)
                            [Bind "xs" Nothing]
                            ( EIf
                                (call "empty?" [EVar "xs"])
                                (lit 0)
                                (EOp OAdd (lit 1) (call "length" [call "tail" [EVar "xs"]]))
                            )
                        , TEFun
                            (Bind "map" Nothing)
                            [Bind "f" Nothing, Bind "xs" Nothing]
                            ( EIf
                                (call "empty?" [EVar "xs"])
                                (EList [])
                                ( EOp
                                    OCons
                                    (EApp (EVar "f") (call "head" [EVar "xs"]))
                                    (call "map" [EVar "f", call "tail" [EVar "xs"]])
                                )
                            )
                        , TEExpr (call "length" [strLit "abc"])
                        , TEExpr (call "map" [lam "x" (EOp OAdd (EVar "x") (lit 1)), ints [1, 2, 3]])
                        , TEExpr (call "map" [EVar "length", EList [strLit "a", strLit "", strLit "bc"]])
                        ]
                typeOfProgram builtinTypes prog @?= Right [int, list int, list int]
                runEvalProgram builtinEnv prog @?= Right [VInt 3, vints [2, 3, 4], vints [1, 0, 2]]
            , testCase "without the builtins, they are unbound" $ do
                assertLeft "should fail" (typeOf M.empty (EVar "head"))
                assertLeft "should fail" (runEval M.empty (EVar "head"))
            ]
        ]
