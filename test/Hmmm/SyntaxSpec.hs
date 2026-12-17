module Hmmm.SyntaxSpec (syntaxTests) where

import Hmmm.Syntax
import Test.Tasty
import Test.Tasty.HUnit

syntaxTests :: TestTree
syntaxTests =
    testGroup
        "SYNTAX"
        [ testGroup
            "Showing literals as source code"
            [ testCase "int" $ show (LInt 12) @?= "12"
            , testCase "negative int" $ show (LInt (-3)) @?= "-3"
            , testCase "true" $ show (LBool True) @?= "true"
            , testCase "false" $ show (LBool False) @?= "false"
            , testCase "char" $ show (LChar 'a') @?= "'a'"
            , testCase "quote char" $ show (LChar '\'') @?= "'\\''"
            , testCase "a literal in an expression" $
                show (EOp OAdd (EVar "n") (ELit (LInt 1))) @?= "n + 1"
            , testCase "a lambda body" $
                show (EAbs (Bind "b" Nothing) (EIf (EVar "b") (ELit (LBool False)) (ELit (LBool True))))
                    @?= "λb -> if b then false else true"
            ]
        , testGroup
            "Uses of a name"
            [ testCase "the uses of a name, in order" $
                -- f x f
                usesOf "f" (at 1 (EApp (at 2 (EApp (at 3 f) (at 4 x))) (at 5 f))) @?= [span' 3, span' 5]
            , testCase "a lambda's parameter hides the name" $
                -- \f -> f
                usesOf "f" (at 1 (EAbs (Bind "f" Nothing) (at 2 f))) @?= []
            , testCase "a let hides the name in its body, but not its value" $
                -- let f = f in f
                usesOf "f" (at 1 (ELet (Bind "f" Nothing) (at 2 f) (at 3 f))) @?= [span' 2]
            , testCase "only located uses are found" $
                usesOf "f" (EApp f x) @?= []
            ]
        ]
  where
    f = EVar "f"
    x = EVar "x"
    -- a distinct span for each number
    span' n = Span (n, 1) (n, 2)
    at n = ELoc (span' n)
