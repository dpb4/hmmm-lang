# hmmm-lang

A strictly typed functional language with full type inference.

Warning: this project is still in its infancy and is subject to constant breaking changes

## Description

hmmm is an interpreted language written in Haskell. All types can be either annotated or omitted, but all types are inferred, and types are checked for errors.

hmmm's features at a glance:
- Full type inference
- Let-polymorphism
- Simple recursion
- Lexical scoping 

### Why is it called hmmm?
1. Because the usefulness of this language is questionable
2. Because the type system is based on [Hindley-Milner](https://en.wikipedia.org/wiki/Hindley%E2%80%93Milner_type_system) (HM) type inference

## Getting Started

### Requirements
- `cabal` version >= 3.0
- `ghc` version >= 9.10.3

I strongly recommend using `ghcup` to manage these versions, for your own sanity

### Usage

This project doesn't have official releases yet, so for now, it needs to be built from source:

1. Clone this repo and `cd` into it
2. Use `cabal build` to build
3. To enter the repl, simply use `cabal run`
4. To interpret a `.hmmm` file, use `cabal run hmmm-lang -- <filepath>`


### Example hmmm code

```
-- produces the nth fibonacci number
let fib (n: int): int =
    if n <= 1 then
        1
    else
        fib (n - 1) + fib (n - 2)

-- repeats an element a set number of times
-- note: polymorphic over elem!
let repeatElem (elem, times: int) =
    if times <= 0 then
        []
    else
        elem ++ (repeatElem elem (times - 1))

let fibs10 =
    let nth = 10 in
        map fib . range 1 nth

let allOnes: list list int = map (repeatElem 1) fibs10

allOnes

-- produces [
--     [1],
--     [1],
--     [1, 1],
--     [1, 1, 1],
--     [1, 1, 1, 1, 1],
--     etc
-- ]
```

## Documentation

## Project status

### Current limitations

### Future plans

