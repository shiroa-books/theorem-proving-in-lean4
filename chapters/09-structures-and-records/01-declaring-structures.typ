#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "9.1. Declaring Structures")

#metadata(none) <declaring-structures>

The structure command is essentially a “front end” for defining inductive data types. Every `structure` declaration introduces a namespace with the same name. The general form is as follows:

```
structure <name> <parameters> <parent-structures> where
      <constructor> :: <fields>
```

Most parts are optional. Here is an example:

```lean
structure Point (α : Type u) where
  mk ::
  x : α
  y : α
```

Values of type `Point` are created using `Point.mk a b
`, and the fields of a point `p
` are accessed using `Point.x p
` and `Point.y p
` (but `p.x
` and `p.y
` also work, see below). The structure command also generates useful recursors and theorems. Here are some of the constructions generated for the declaration above.

```lean
-- a Type
#check Point
-- Point.{u} (α : Type u) : Type u

-- the eliminator
#check @Point.rec
/-
@Point.rec : {α : Type u_2} →
  {motive : Point α → Sort u_1} → ((x y : α) → motive { x := x, y := y }) → (t : Point α) → motive t
-/

-- the constructor
#check @Point.mk
-- @Point.mk : {α : Type u_1} → α → α → Point α

-- a projection
#check @Point.x
-- @Point.x : {α : Type u_1} → Point α → α

-- a projection
#check @Point.y
-- @Point.y : {α : Type u_1} → Point α → α
```

If the constructor name is not provided, then a constructor is named `mk` by default.

Here are some simple theorems and expressions that use the generated constructions. As usual, you can avoid the prefix `Point` by using the command `open Point`.

```lean
#eval Point.x (Point.mk 10 20)
-- 10

#eval Point.y (Point.mk 10 20)
-- 20

open Point

example (a b : α) : x (mk a b) = a :=
  rfl

example (a b : α) : y (mk a b) = b :=
  rfl
```

Given `p : Point Nat`, the dot notation `p.x
` is shorthand for `Point.x p
`. This provides a convenient way of accessing the fields of a structure.

```lean
def p := Point.mk 10 20

#check p.x
-- p.x : Nat
#eval p.x
-- 10
#eval p.y
-- 20
```

The dot notation is convenient not just for accessing the projections of a record, but also for applying functions defined in a namespace with the same name. Recall from the #cross-link("/chapters/03-propositions-and-proofs/03-propositional-logic.typ")[Conjunction section] if `p` has type `Point`, the expression `p.foo` is interpreted as `Point.foo p`, assuming that the first non-implicit argument to `foo` has type `Point`. The expression `p.add q` is therefore shorthand for `Point.add p q` in the example below.

```lean
structure Point (α : Type u) where
  x : α
  y : α
deriving Repr

def Point.add (p q : Point Nat) :=
  mk (p.x + q.x) (p.y + q.y)

def p : Point Nat := Point.mk 1 2
def q : Point Nat := Point.mk 3 4

#eval p.add q
-- { x := 4, y := 6 }
```

In the next chapter, you will learn how to define a function like `add` so that it works generically for elements of `Point α
` rather than just `Point Nat
`, assuming `α
` has an associated addition operation.

More generally, given an expression `p.foo x y z` where `p : Point`, Lean will insert `p` at the first argument to `Point.foo` of type `Point`. For example, with the definition of scalar multiplication below, `p.smul 3` is interpreted as `Point.smul 3 p`.

```lean
def Point.smul (n : Nat) (p : Point Nat) :=
  Point.mk (n * p.x) (n * p.y)

def p : Point Nat := Point.mk 1 2

#eval p.smul 3
-- { x := 3, y := 6 }

example {p : Point Nat} : p.smul 3 = Point.smul 3 p := rfl
```

It is common to use a similar trick with the `List.map` function, which takes a list as its second non-implicit argument:

```lean
#check @List.map
-- @List.map : {α : Type u_1} → {β : Type u_2} → (α → β) → List α → List β

def xs : List Nat := [1, 2, 3]
def f : Nat → Nat := fun x => x * x

#eval xs.map f
-- [1, 4, 9]

example {xs : List α} {f : α → β} :
    xs.map f = List.map f xs :=
  rfl
```

Here `xs.map f` is interpreted as `List.map f xs`.
