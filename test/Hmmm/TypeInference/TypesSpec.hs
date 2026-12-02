module Hmmm.TypeInference.TypesSpec (substitutionTests) where

import qualified Data.Map as M
import qualified Data.Set as S
import Helpers
import Hmmm.Types
import Test.Tasty
import Test.Tasty.HUnit

substitutionTests :: TestTree
substitutionTests =
    testGroup
        "Substitution"
        [ testGroup
            "Showing types"
            [ testCase "atoms" $ do
                show int @?= "Int"
                show (var "0") @?= "t0"
            , testCase "functions are right-associative" $
                show (int ~> int ~> int) @?= "Int -> Int -> Int"
            , testCase "a function argument is parenthesized" $
                show ((int ~> int) ~> int) @?= "(Int -> Int) -> Int"
            , testCase "constructors bind tighter than ->" $ do
                show (list int ~> int) @?= "List Int -> Int"
                show (int ~> pair int bool) @?= "Int -> Pair Int Bool"
            , testCase "a list of functions" $ show (list (int ~> int)) @?= "List (Int -> Int)"
            , testCase "nested lists" $ show (list (list int)) @?= "List (List Int)"
            , testCase "pair components" $ do
                show (pair (int ~> int) bool) @?= "Pair (Int -> Int) Bool"
                show (pair (pair int bool) (list char)) @?= "Pair (Pair Int Bool) (List Char)"
                show (pair (var "0") (var "1")) @?= "Pair t0 t1"
            , testCase "annotation types show the same way" $
                show (TC (TCList (TC (TCFun (T CInt) (T CBool))))) @?= "List (Int -> Bool)"
            ]
        , testCase "applySubst replaces variables inside functions" $
            applySubst (M.fromList [(tv "a", int)]) (var "a" ~> var "b")
                @?= int ~> var "b"
        , testCase "applySubst replaces variables inside pairs" $
            applySubst (M.fromList [(tv "a", int)]) (pair (var "a") (pair (var "b") (var "a")))
                @?= pair int (pair (var "b") int)
        , testCase "free vars of a pair are those of both components" $
            freeTypeVars (pair (var "a") (list (var "b")))
                @?= S.fromList [tv "a", tv "b"]
        , testCase "compose s1 s2 applies s2 first, then s1" $ do
            let s1 = M.fromList [(tv "b", int)]
                s2 = M.fromList [(tv "a", var "b")]
                s = compose s1 s2
            applySubst s (var "a") @?= int
            applySubst s (var "b") @?= int
        , testCase "free vars of a polytype exclude quantified vars" $
            freeTypeVars (ForAll (S.singleton (tv "a")) (var "a" ~> var "b"))
                @?= S.singleton (tv "b")
        , testCase "applySubst on a polytype leaves quantified vars alone" $ do
            let ForAll _ t =
                    applySubst
                        (M.fromList [(tv "a", int), (tv "b", bool)])
                        (ForAll (S.singleton (tv "a")) (var "a" ~> var "b"))
            t @?= var "a" ~> bool
        ]
