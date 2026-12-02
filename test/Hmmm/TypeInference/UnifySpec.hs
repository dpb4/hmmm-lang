module Hmmm.TypeInference.UnifySpec (unifyTests) where

import Control.Monad.Except (runExcept)
import qualified Data.Map as M
import Helpers
import Hmmm.Types
import Hmmm.Unify
import Test.Tasty
import Test.Tasty.HUnit

runUnify :: TypeMaybe -> TypeMaybe -> Either String Subst
runUnify a b = runExcept (unify a b)

unifyTests :: TestTree
unifyTests =
    testGroup
        "Unification"
        [ testCase "identical types give empty substitution" $
            runUnify (int ~> bool) (int ~> bool) @?= Right M.empty
        , testCase "variable on the left" $
            runUnify (var "a") int @?= Right (M.fromList [(tv "a", int)])
        , testCase "variable on the right" $
            runUnify int (var "a") @?= Right (M.fromList [(tv "a", int)])
        , testCase "mismatched literals fail" $
            assertLeft "Int ~ Bool should fail" (runUnify int bool)
        , testCase "function vs literal fails" $
            assertLeft "Int -> Int ~ Int should fail" (runUnify (int ~> int) int)
        , testCase "occurs check" $
            assertLeft "a ~ a -> Int should fail" (runUnify (var "a") (var "a" ~> int))
        , testCase "input bindings propagate to outputs" $ do
            let r = runUnify (var "a" ~> var "a") (int ~> var "b")
            fmap (`applySubst` var "a") r @?= Right int
            fmap (`applySubst` var "b") r @?= Right int
        , testCase "a -> a ~ Int -> Bool fails" $
            assertLeft "should fail" (runUnify (var "a" ~> var "a") (int ~> bool))
        , testCase "pair components unify" $ do
            let r = runUnify (pair (var "a") (var "b")) (pair int bool)
            fmap (`applySubst` var "a") r @?= Right int
            fmap (`applySubst` var "b") r @?= Right bool
        , testCase "Pair Int Bool ~ Pair Bool Int fails" $
            assertLeft "should fail" (runUnify (pair int bool) (pair bool int))
        , testCase "first component bindings propagate to the second" $
            assertLeft "Pair a a ~ Pair Int Bool should fail" (runUnify (pair (var "a") (var "a")) (pair int bool))
        , testCase "second component bindings propagate back to the first" $ do
            let r = runUnify (pair (var "a") (var "b")) (pair (var "b") int)
            fmap (`applySubst` var "a") r @?= Right int
            fmap (`applySubst` var "b") r @?= Right int
        , testCase "pair vs list fails" $
            assertLeft "should fail" (runUnify (pair int int) (list int))
        , testCase "pair vs function fails" $
            assertLeft "should fail" (runUnify (pair int int) (int ~> int))
        , testCase "pair occurs check" $
            assertLeft "a ~ Pair a Int should fail" (runUnify (var "a") (pair (var "a") int))
        , testCase "solve threads substitutions through constraints" $ do
            let r = runSolve [Constraint (var "a") (var "b"), Constraint (var "b") int]
            fmap (`applySubst` var "a") r @?= Right int
        ]
