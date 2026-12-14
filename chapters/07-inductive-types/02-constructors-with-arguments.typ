#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7.2. Constructors with Arguments")

#metadata(none) <constructors-with-arguments>

Enumerated types are a very special case of inductive types, in which the constructors take no arguments at all. In general, a “construction” can depend on data, which is then represented in the constructed argument. Consider the definitions of the product type and sum type in the library:

```lean
inductive Prod (α : Type u) (β : Type v)
  | mk : α → β → Prod α β

inductive Sum (α : Type u) (β : Type v) where
  | inl : α → Sum α β
  | inr : β → Sum α β
```

Consider what is going on in these examples. The product type has one constructor, `Prod.mk
`, which takes two arguments. To define a function on `Prod α β`, we can assume the input is of the form `Prod.mk a b
`, and we have to specify the output, in terms of `a` and `b`. We can use this to define the two projections for `Prod`. Remember that the standard library defines notation `α × β
` for `Prod α β` and `(a, b)
` for `Prod.mk a b
`.

```lean
def fst {α : Type u} {β : Type v} (p : Prod α β) : α :=
  match p with
  | Prod.mk a b => a

def snd {α : Type u} {β : Type v} (p : Prod α β) : β :=
  match p with
  | Prod.mk a b => b
```

The function `fst` takes a pair, `p`. The `match` interprets `p` as a pair, `Prod.mk a b`. Recall also from #cross-link("/chapters/02-dependent-type-theory.typ")[Dependent Type Theory] that to give these definitions the greatest generality possible, we allow the types `α` and `β` to belong to any universe.

Here is another example where we use the recursor `Prod.casesOn
` instead of `match`.

```lean
def prod_example (p : Bool × Nat) : Nat :=
  Prod.casesOn (motive := fun _ => Nat) p
    (fun b n => cond b (2 * n) (2 * n + 1))

#eval prod_example (true, 3)
-- 6

#eval prod_example (false, 3)
-- 7
```

The argument `motive` is used to specify the type of the object you want to construct, and it is a function because it may depend on the pair. The `cond` function is a boolean conditional: `cond b t1 t2
` returns `t1
` if `b
` is true, and `t2
` otherwise. The function `prod_example` takes a pair consisting of a boolean, `b`, and a number, `n`, and returns either `2 * n` or `2 * n + 1` according to whether `b` is true or false.

In contrast, the sum type has _two_ constructors, `inl
` and `inr
` (for “insert left” and “insert right”), each of which takes _one_ (explicit) argument. To define a function on `Sum α β
`, we have to handle two cases: either the input is of the form `inl a
`, in which case we have to specify an output value in terms of `a`, or the input is of the form `inr b
`, in which case we have to specify an output value in terms of `b`.

```lean
def sum_example (s : Sum Nat Nat) : Nat :=
  Sum.casesOn (motive := fun _ => Nat) s
    (fun n => 2 * n)
    (fun n => 2 * n + 1)

#eval sum_example (Sum.inl 3)
-- 6

#eval sum_example (Sum.inr 3)
-- 7
```

This example is similar to the previous one, but now an input to `sum_example` is implicitly either of the form `inl n
` or `inr n
`. In the first case, the function returns `2 * n
`, and the second case, it returns `2 * n + 1
`.

Notice that the product type depends on parameters `α β : Type` which are arguments to the constructors as well as `Prod
`. Lean detects when these arguments can be inferred from later arguments to a constructor or the return type, and makes them implicit in that case.

In #cross-link("/chapters/07-inductive-types/04-defining-the-natural-numbers.typ")[Defining the Natural Numbers] we will see what happens when the constructor of an inductive type takes arguments from the inductive type itself. What characterizes the examples we consider in this section is that each constructor relies only on previously specified types.

Notice that a type with multiple constructors is disjunctive: an element of `Sum α β
` is either of the form `inl a
` _or_ of the form `inl b
`. A constructor with multiple arguments introduces conjunctive information: from an element `Prod.mk a b
` of `Prod α β
` we can extract `a` _and_ `b`. An arbitrary inductive type can include both features, by having any number of constructors, each of which takes any number of arguments.

As with function definitions, Lean's inductive definition syntax will let you put named arguments to the constructors before the colon:

```lean
inductive Prod (α : Type u) (β : Type v) where
  | mk (fst : α) (snd : β) : Prod α β

inductive Sum (α : Type u) (β : Type v) where
  | inl (a : α) : Sum α β
  | inr (b : β) : Sum α β
```

The results of these definitions are essentially the same as the ones given earlier in this section.

A type, like `Prod`, that has only one constructor is purely conjunctive: the constructor simply packs the list of arguments into a single piece of data, essentially a tuple where the type of subsequent arguments can depend on the type of the initial argument. We can also think of such a type as a “record” or a “structure”. In Lean, the keyword `structure` can be used to define such an inductive type as well as its projections, at the same time.

```lean
structure Prod (α : Type u) (β : Type v) where
  mk ::
  fst : α
  snd : β
```

This example simultaneously introduces the inductive type, `Prod`, its constructor, `mk`, the usual eliminators (`rec` and `recOn`), as well as the projections, `fst` and `snd`, as defined above.

If you do not name the constructor, Lean uses `mk` as a default. For example, the following defines a record to store a color as a triple of RGB values:

```lean
structure Color where
  red : Nat
  green : Nat
  blue : Nat
deriving Repr

def yellow := Color.mk 255 255 0

#eval Color.red yellow
-- 255
```

The definition of `yellow` forms the record with the three values shown, and the projection `Color.red` returns the red component.

The `structure` command is especially useful for defining algebraic structures, and Lean provides substantial infrastructure to support working with them. Here, for example, is the definition of a semigroup:

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
```

We will see more examples in the chapter on #cross-link("/chapters/09-structures-and-records.typ")[structures and records].

We have already discussed the dependent product type `Sigma`:

```lean
inductive Sigma {α : Type u} (β : α → Type v) where
  | mk : (a : α) → β a → Sigma β
```

Two more examples of inductive types in the library are the following:

```lean
inductive Option (α : Type u) where
  | none : Option α
  | some : α → Option α

inductive Inhabited (α : Type u) where
  | mk : α → Inhabited α
```

In the semantics of dependent type theory, there is no built-in notion of a partial function. Every element of a function type `α → β
` or a dependent function type `(a : α) → β
` is assumed to have a value at every input. The `Option
` type provides a way of representing partial functions. An element of `Option β
` is either `none
` or of the form `some b
`, for some value `b : β`. Thus we can think of an element `f
` of the type `α → Option β
` as being a partial function from `α
` to `β
`: for every `a : α`, `f a
` either returns `none
`, indicating `f a
` is “undefined”, or `some b
`.

An element of `Inhabited α
` is simply a witness to the fact that there is an element of `α
`. Later, we will see that `Inhabited
` is an example of a _type class_ in Lean: Lean can be instructed that suitable base types are inhabited, and can automatically infer that other constructed types are inhabited on that basis.

As exercises, we encourage you to develop a notion of composition for partial functions from `α
` to `β
` and `β
` to `γ
`, and show that it behaves as expected. We also encourage you to show that `Bool
` and `Nat
` are inhabited, that the product of two inhabited types is inhabited, and that the type of functions to an inhabited type is inhabited.
