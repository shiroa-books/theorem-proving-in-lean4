#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.2. Types as objects")

#metadata(none) <types-as-objects>

One way in which Lean's dependent type theory extends simple type theory is that types themselves—entities like `Nat
` and `Bool
`—are first-class citizens, which is to say that they themselves are objects. For that to be the case, each of them also has to have a type.

```lean
#check Nat
-- Nat : Type
#check Bool
-- Bool : Type
#check Nat → Bool
-- Nat → Bool : Type
#check Nat × Bool
-- Nat × Bool : Type
#check Nat → Nat
-- Nat → Nat : Type
#check Nat × Nat → Nat
-- Nat × Nat → Nat : Type
#check Nat → Nat → Nat
-- Nat → Nat → Nat : Type
#check Nat → (Nat → Nat)
-- Nat → Nat → Nat : Type
#check Nat → Nat → Bool
-- Nat → Nat → Bool : Type
#check (Nat → Nat) → Nat
-- (Nat → Nat) → Nat : Type
```

You can see that each one of the expressions above is an object of type `Type
`. You can also declare new constants for types:

```lean
def α : Type := Nat
def β : Type := Bool
def F : Type → Type := List
def G : Type → Type → Type := Prod

#check α
-- α : Type
#check F α
-- F α : Type
#check F Nat
-- F Nat : Type
#check G α
-- G α : Type → Type
#check G α β
-- G α β : Type
#check G α Nat
-- G α Nat : Type
```

As the example above suggests, you have already seen an example of a function of type `Type → Type → Type
`, namely, the Cartesian product `Prod
`:

```lean
def α : Type := Nat
def β : Type := Bool

#check Prod α β
-- α × β : Type
#check α × β
-- α × β : Type

#check Prod Nat Nat
-- Nat × Nat : Type
#check Nat × Nat
-- Nat × Nat : Type
```

Here is another example: given any type `α`, the type `List α` denotes the type of lists of elements of type `α`.

```lean
def α : Type := Nat

#check List α
-- List α : Type
#check List Nat
-- List Nat : Type
```

Given that every expression in Lean has a type, it is natural to ask: what type does `Type
` itself have?

```lean
#check Type
-- Type : Type 1
```

You have actually come up against one of the most subtle aspects of Lean's typing system. Lean's underlying foundation has an infinite hierarchy of types:

```lean
#check Type
-- Type : Type 1
#check Type 1
-- Type 1 : Type 2
#check Type 2
-- Type 2 : Type 3
#check Type 3
-- Type 3 : Type 4
#check Type 4
-- Type 4 : Type 5
```

Think of `Type 0
` as a universe of “small” or “ordinary” types. `Type 1
` is then a larger universe of types, which contains `Type 0
` as an element, and `Type 2
` is an even larger universe of types, which contains `Type 1
` as an element. The list is infinite: there is a `Type n
` for every natural number `n
`. `Type
` is an abbreviation for `Type 0
`:

```lean
#check Type
-- Type : Type 1
#check Type 0
-- Type : Type 1
```

The following table may help concretize the relationships being discussed. Movement along the x-axis represents a change in the universe, while movement along the y-axis represents a change in what is sometimes referred to as “degree”.

#table(
  columns: 6,
  table.header([sort], [`Prop
` (`Sort 0
`)], [`Type
` (`Sort 1
`)], [`Type 1
` (`Sort 2
`)], [`Type 2
` (`Sort 3
`)], [...]),
  [type],
  [`True
`],
  [`Bool
`],
  [`Nat -> Type
`],
  [`Type -> Type 1
`],
  [...],
  [term],
  [`True.intro
`],
  [`true
`],
  [`fun n => Fin n
`],
  [`fun (_ : Type) => Type
`],
  [...],
)

Some operations, however, need to be _polymorphic_ over type universes. For example, `List α
` should make sense for any type `α
`, no matter which type universe `α
` lives in. This explains the type signature of the function `List
`:

```lean
#check List
-- List.{u} (α : Type u) : Type u
```

Here `u` is a variable ranging over type levels. The output of the `#check` command means that whenever `α
` has type `Type u
`, `List α
` also has type `Type u
`. The function `Prod
` is similarly polymorphic:

```lean
#check Prod
-- Prod.{u, v} (α : Type u) (β : Type v) : Type (max u v)
```

To define polymorphic constants, Lean allows you to declare universe variables explicitly using the `universe` command:

```lean
universe u

def F (α : Type u) : Type u := Prod α α

#check F
-- F.{u} (α : Type u) : Type u
```

You can avoid the `universe` command by providing the universe parameters when defining `F`:

```lean
def F.{u} (α : Type u) : Type u := Prod α α

#check F
-- F.{u} (α : Type u) : Type u
```
