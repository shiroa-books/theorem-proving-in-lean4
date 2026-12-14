#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.1. Simple Type Theory")

#metadata(none) <simple-type-theory>

“Type theory” gets its name from the fact that every expression has an associated _type_. For example, in a given context, `x + 0` may denote a natural number and `f` may denote a function on the natural numbers. For those who like precise definitions, a Lean natural number is an arbitrary-precision unsigned integer.

Here are some examples of how you can declare objects in Lean and check their types.

```lean
/- Define some constants. -/

def m : Nat := 1       -- m is a natural number
def n : Nat := 0
def b1 : Bool := true  -- b1 is a Boolean
def b2 : Bool := false

/- Check their types. -/

#check m
-- m : Nat
#check n
-- n : Nat
#check n + 0
-- n + 0 : Nat
#check m * (n + 0)
-- m * (n + 0) : Nat
#check b1
-- b1 : Bool
-- "&&" is the Boolean and
#check b1 && b2
-- b1 && b2 : Bool
-- Boolean or
#check b1 || b2
-- b1 || b2 : Bool
-- Boolean "true"
#check true
-- Bool.true : Bool

/- Evaluate -/

#eval 5 * 4
-- 20
#eval m + 2
-- 3
#eval b1 && b2
-- false
```

Any text between `/-` and `-/` constitutes a comment block that is ignored by Lean. Similarly, two dashes `--
` indicate that the rest of the line contains a comment that is also ignored. Comment blocks can be nested, making it possible to “comment out” chunks of code, just as in many programming languages.

The `def` keyword declares new constant symbols into the working environment. In the example above, `def m : Nat := 1` defines a new constant `m` of type `Nat
` whose value is `1`. The `#check` command asks Lean to report their types; in Lean, auxiliary commands that query the system for information typically begin with the hash (\#) symbol. The `#eval` command asks Lean to evaluate the given expression. You should try declaring some constants and type checking some expressions on your own. Declaring new objects in this manner is a good way to experiment with the system.

What makes simple type theory powerful is that you can build new types out of others. For example, if `a
` and `b
` are types, `a -> b
` denotes the type of functions from `a
` to `b
`, and `a × b
` denotes the type of pairs consisting of an element of `a
` paired with an element of `b
`, also known as the _Cartesian product_. Note that `×` is a Unicode symbol. The judicious use of Unicode improves legibility, and all modern editors have great support for it. In the Lean standard library, you often see Greek letters to denote types, and the Unicode symbol `→` as a more compact version of `->`.

```lean
#check Nat → Nat      -- type the arrow as “\to” or "\r"
-- Nat → Nat : Type
#check Nat -> Nat     -- alternative ASCII notation
-- Nat → Nat : Type

#check Nat × Nat      -- type the product as "\times"
-- Nat × Nat : Type
#check Prod Nat Nat   -- alternative notation
-- Nat × Nat : Type

#check Nat → Nat → Nat
-- Nat → Nat → Nat : Type
#check Nat → (Nat → Nat)  -- same type as above
-- Nat → Nat → Nat : Type

#check Nat × Nat → Nat
-- Nat × Nat → Nat : Type
#check (Nat → Nat) → Nat -- a "functional"
-- (Nat → Nat) → Nat : Type
```

```lean
#check Nat.succ
-- Nat.succ (n : Nat) : Nat
#check (0, 1)
-- (0, 1) : Nat × Nat
#check Nat.add
-- Nat.add : Nat → Nat → Nat

#check Nat.succ 2
-- Nat.succ 2 : Nat
#check Nat.add 3
-- Nat.add 3 : Nat → Nat
#check Nat.add 5 2
-- Nat.add 5 2 : Nat
#check (5, 9).1
-- (5, 9).fst : Nat
#check (5, 9).2
-- (5, 9).snd : Nat

#eval Nat.succ 2
-- 3
#eval Nat.add 5 2
-- 7
#eval (5, 9).1
-- 5
#eval (5, 9).2
-- 9
```

Once again, you should try some examples on your own.

Let's take a look at some basic syntax. You can enter the Unicode arrow `→` by typing `\to` or `\r` or `\->`. You can also use the ASCII alternative `->`, so the expressions `Nat -> Nat
` and `Nat → Nat
` mean the same thing. Both expressions denote the type of functions that take a natural number as input and return a natural number as output. The Unicode symbol `×` for the Cartesian product is entered as `\times`. You will generally use lower-case Greek letters like `α`, `β`, and `γ` to range over types. You can enter these particular ones with `\a`, `\b`, and `\g`.

There are a few more things to notice here. First, the application of a function `f
` to a value `x
` is denoted `f x
` (e.g., `Nat.succ 2
`). Second, when writing type expressions, arrows associate to the _right_; for example, the type of `Nat.add
` is `Nat → Nat → Nat
` which is equivalent to `Nat → (Nat → Nat)
`. Thus you can view `Nat.add
` as a function that takes a natural number and returns another function that takes a natural number and returns a natural number. In type theory, this is generally more convenient than writing `Nat.add
` as a function that takes a pair of natural numbers as input and returns a natural number as output. For example, it allows you to “partially apply” the function `Nat.add
`.  The example above shows that `Nat.add 3
` has type `Nat → Nat
`, that is, `Nat.add 3
` returns a function that “waits” for a second argument, `n
`, which is then equivalent to writing `Nat.add 3 n
`.

You have seen that if you have `m : Nat` and `n : Nat`, then `(m, n)
` denotes the ordered pair of `m
` and `n
` which is of type `Nat × Nat
`. This gives you a way of creating pairs of natural numbers. Conversely, if you have `p : Nat × Nat`, then you can write `p.1 : Nat
` and `p.2 : Nat
`. This gives you a way of extracting its two components.
