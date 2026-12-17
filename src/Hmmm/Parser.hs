module Hmmm.Parser (
    runParse,
    parseAbs,
    parseApp,
    parseAtom,
    parseBinding,
    parseExpr,
    parseId,
    parseIf,
    parseLet,
    parseList,
    parseLit,
    parseType,
    runParseTopExprs,
    parseTopExpr,
    parseTopLet,
    parseTopFun,
) where

import Hmmm.Syntax
import Hmmm.Types

import Data.Char (isLetter)
import Data.Functor.Identity

import Text.Parsec
import Text.Parsec.Expr
import Text.Parsec.Language (emptyDef)
import Text.Parsec.String
import qualified Text.Parsec.Token as Tok

{- | parse a whole input string;
leading/trailing whitespace is allowed, trailing input is not
-}
runParse :: String -> Either String Expr
runParse input =
    case parse (whiteSpace *> parseExpr <* eof) "input" input of
        Left err -> Left $ show err
        Right expr -> Right expr

hmmmDef :: Tok.LanguageDef ()
hmmmDef =
    emptyDef
        { Tok.identStart = satisfy (\c -> isLetter c && c /= 'λ')
        , Tok.identLetter = alphaNum <|> char '?'
        , Tok.commentLine = "--"
        , Tok.reservedNames = ["if", "then", "else", "let", "in", "true", "false", "and", "or"]
        , Tok.reservedOpNames = ["+", "-", "->", "=", ":", "\\", "λ", ",", "==", "/=", ">", "<", ">=", "<=", "and", "or", "++", "+++", "."]
        }

{- | every token parser consumes the whitespace after,
SO NO OTHER PARSER needs to deal with whitespace
-}
lexer :: Tok.TokenParser ()
lexer = Tok.makeTokenParser hmmmDef

identifier :: Parser String
identifier = Tok.identifier lexer

reserved :: String -> Parser ()
reserved = Tok.reserved lexer

reservedOp :: String -> Parser ()
reservedOp = Tok.reservedOp lexer

parens :: Parser a -> Parser a
parens = Tok.parens lexer

brackets :: Parser a -> Parser a
brackets = Tok.brackets lexer

whiteSpace :: Parser ()
whiteSpace = Tok.whiteSpace lexer

-- | union two spans, leftmost to rightmost location
spanned :: (Expr -> Expr -> Expr) -> Expr -> Expr -> Expr
spanned f a b = maybe id ELoc ((<>) <$> spanOf a <*> spanOf b) (f a b)

-- | record the source location of an expression
located :: Parser Expr -> Parser Expr
located p = do
    start <- getPosition
    e <- p
    end <- getPosition
    return $ ELoc (Span (pos start) (pos end)) (unLocated e)
  where
    pos s = (sourceLine s, sourceColumn s)

opTable :: OperatorTable String () Identity Expr
opTable =
    [
        [ Infix (spanned (EOp OAdd) <$ (continued *> reservedOp "+")) AssocLeft
        , Infix (spanned (EOp OSub) <$ (continued *> reservedOp "-")) AssocLeft
        ]
    ,
        [ Infix (spanned (EOp OCons) <$ (continued *> reservedOp "++")) AssocRight
        , Infix (spanned (EOp OAppend) <$ (continued *> reservedOp "+++")) AssocRight
        ]
    ,
        [ Infix (spanned (EOp OEq) <$ (continued *> reservedOp "==")) AssocNone
        , Infix (spanned (EOp ONeq) <$ (continued *> reservedOp "/=")) AssocNone
        , Infix (spanned (EOp OGt) <$ (continued *> reservedOp ">")) AssocNone
        , Infix (spanned (EOp OGeq) <$ (continued *> reservedOp ">=")) AssocNone
        , Infix (spanned (EOp OLt) <$ (continued *> reservedOp "<")) AssocNone
        , Infix (spanned (EOp OLeq) <$ (continued *> reservedOp "<=")) AssocNone
        ]
    ,
        [ Infix (spanned (EOp OAnd) <$ (continued *> reservedOp "and")) AssocLeft
        ]
    ,
        [ Infix (spanned (EOp OOr) <$ (continued *> reservedOp "or")) AssocLeft
        ]
    , -- application with the lowest precedence, like haskell's $: f . g x = f (g x)
      -- it is only syntax, so it desugars to an ordinary application

        [ Infix (spanned EApp <$ (continued *> reservedOp ".")) AssocRight
        ]
    ]

-- | operators bind looser than application: f x + 1 = (f x) + 1
parseExpr :: Parser Expr
parseExpr = buildExpressionParser opTable parseApp

{- | succeeds only if the next token is not at the start of a line;
a token in column 1 begins a new top-level item, so an expression can only
continue onto the next line if that line is indented
-}
continued :: Parser ()
continued = do
    col <- sourceColumn <$> getPosition
    if col > 1 then return () else parserZero

-- | application is left-associative: f x y = (f x) y
parseApp :: Parser Expr
parseApp = foldl1 (spanned EApp) <$> ((:) <$> parseAtom <*> many (continued *> parseAtom))

parseAtom :: Parser Expr
parseAtom =
    located $
        parseIf
            <|> parseLet
            <|> parseAbs
            <|> parseLit
            <|> (EVar <$> parseId)
            <|> parseList
            <|> parens parseExpr

-- | an identifier that is not a reserved word
parseId :: Parser Name
parseId = identifier

parseIf :: Parser Expr
parseIf =
    EIf
        <$> (reserved "if" *> parseExpr)
        <*> (reserved "then" *> parseExpr)
        <*> (reserved "else" *> parseExpr)

{- | a lambda takes one bare parameter, @λx -> e@, or a parenthesized list, @λ(a, b: int) -> e@;
an annotated parameter needs parentheses, since in
@λx: int -> x@ the arrow could belong to the type or the lambda
-}
parseAbs :: Parser Expr
parseAbs = do
    params <- (reservedOp "\\" <|> reservedOp "λ") *> (parens (sepBy1 parseBinding (reservedOp ",")) <|> unannotated)
    body <- reservedOp "->" *> parseExpr
    -- several parameters are sugar for nested lambdas: λ(a, b) -> e = λa -> λb -> e
    return $ foldr EAbs body params
  where
    unannotated = (: []) . (`Bind` Nothing) <$> parseId

parseLet :: Parser Expr
parseLet =
    ELet
        <$> (reserved "let" *> parseBinding)
        <*> (reservedOp "=" *> parseExpr)
        <*> (reserved "in" *> parseExpr)

-- | a string literal is shorthand for a list of chars: @"ab"@ = @['a', 'b']@
parseLit :: Parser Expr
parseLit =
    ( ELit
        <$> ( (LInt <$> Tok.natural lexer)
                <|> (LBool True <$ reserved "true")
                <|> (LBool False <$ reserved "false")
                <|> (LChar <$> Tok.charLiteral lexer)
            )
    )
        <|> (EList . map (ELit . LChar) <$> Tok.stringLiteral lexer)

parseList :: Parser Expr
parseList = EList <$> brackets (sepBy parseExpr (reservedOp ","))

-- | a name with an optional type annotation: @x@ or @x: T@
parseBinding :: Parser Binding
parseBinding = Bind <$> parseId <*> optionMaybe (reservedOp ":" *> parseType)

parseType :: Parser Type
parseType = do
    start <- getPosition
    t <- parseFunType
    end <- getPosition
    return $ TLoc (Span (pos start) (pos end)) t
  where
    pos s = (sourceLine s, sourceColumn s)

parseFunType :: Parser Type
parseFunType = foldr1 (\a b -> TC (TCFun a b)) <$> sepBy1 parseTypeAtom (reservedOp "->")

{- | parse a type annotation hole;
can either be anonymous (_) or named (_name)
-}
parseHole :: Parser Type
parseHole = Tok.lexeme lexer $ do
    _ <- char '_'
    maybeToHole <$> optionMaybe name
  where
    maybeToHole = H . maybe HAnon HNamed
    name = many1 (Tok.identLetter hmmmDef)

{- | list types can be written @[T]@ or @List T@; @str@ is a synonym for @[Char]@;
@List@ applies to a single type atom, so it binds tighter than @->@:
@List Int -> Int@ = @(List Int) -> Int@
-}
parseTypeAtom :: Parser Type
parseTypeAtom =
    parens parseFunType
        <|> (tlist <$> brackets parseFunType)
        <|> parseHole
        <|> (named =<< identifier)
        <?> "type"
  where
    tlist = TC . TCList
    tpair a b = TC (TCPair a b)
    named name = case name of
        "Int" -> return $ T CInt
        "Bool" -> return $ T CBool
        "Char" -> return $ T CChar
        "Str" -> return $ tlist (T CChar)
        "List" -> tlist <$> parseTypeAtom
        "Pair" -> tpair <$> parseTypeAtom <*> parseTypeAtom
        _ -> unexpected $ "type name " ++ show name

{- | a top-level let is a function definition, a value definition, or,
if followed by @in@, an ordinary let expression
-}
parseTopLet :: Parser TopExpr
parseTopLet = do
    name <- reserved "let" *> parseId
    parseTopFun name <|> parseTopValue name

parseTopValue :: Name -> Parser TopExpr
parseTopValue name = do
    bind <- Bind name <$> optionMaybe (reservedOp ":" *> parseType)
    val <- reservedOp "=" *> parseExpr
    -- if val is followed by @in@, parse the body of the let
    option (TELet bind val) (TEExpr . ELet bind val <$> (reserved "in" *> parseExpr))

parseTopFun :: Name -> Parser TopExpr
parseTopFun name =
    returnTypeLast
        <$> parens (sepBy parseBinding (reservedOp ","))
        <*> optionMaybe (reservedOp ":" *> parseType)
        <*> (reservedOp "=" *> parseExpr)
  where
    returnTypeLast params rett = TEFun (Bind name rett) params

parseTopExpr :: Parser TopExpr
parseTopExpr = parseTopLet <|> (TEExpr <$> parseExpr)

runParseTopExprs :: String -> Either String [TopExpr]
runParseTopExprs input =
    case parse (whiteSpace *> many1 parseTopExpr <* eof) "input" input of
        Left err -> Left $ show err
        Right exprs -> Right exprs
