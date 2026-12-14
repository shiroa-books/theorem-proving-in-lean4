#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.8. What makes dependent type theory dependent?")

#metadata(none) <what-makes-dependent-type-theory-dependent>

The short explanation is that types can depend on parameters. You have already seen a nice example of this: the type `List α
` depends on the argument `α
`, and this dependence is what distinguishes `List Nat
` and `List Bool
`. For another example, consider the type `Vector α n
`, the type of vectors of elements of `α
` of length `n
`.  This type depends on _two_ parameters: the type of the elements in the vector (`α : Type`) and the length of the vector `n : Nat`.

Suppose you wish to write a function `cons` which inserts a new element at the head of a list. What type should `cons` have? Such a function is _polymorphic_: you expect the `cons` function for `Nat
`, `Bool
`, or an arbitrary type `α` to behave the same way. So it makes sense to take the type to be the first argument to `cons`, so that for any type, `α
`, `cons α
` is the insertion function for lists of type `α
`. In other words, for every `α
`, `cons α
` is the function that takes an element `a : α` and a list `as : List α`, and returns a new list, so you have `cons α a as : List α
`.

It is clear that `cons α
` should have type `α → List α → List α
`. But what type should `cons` have?  A first guess might be `Type → α → List α → List α
`, but, on reflection, this does not make sense: the `α` in this expression does not refer to anything, whereas it should refer to the argument of type `Type
`.  In other words, _assuming_ `α : Type` is the first argument to the function, the type of the next two elements are `α
` and `List α
`. These types vary depending on the first argument, `α`.

```lean
def cons (α : Type) (a : α) (as : List α) : List α :=
  List.cons a as

#check cons Nat
-- cons Nat : Nat → List Nat → List Nat
#check cons Bool
-- cons Bool : Bool → List Bool → List Bool
#check cons
-- cons (α : Type) (a : α) (as : List α) : List α
```

This is an instance of a _dependent function type_, or *dependent arrow type*. Given `α : Type` and `β : α → Type`, think of `β
` as a family of types over `α
`, that is, a type `β a
` for each `a : α`. In that case, the type `(a : α) → β a
` denotes the type of functions `f
` with the property that, for each `a : α`, `f a
` is an element of `β a
`. In other words, the type of the value returned by `f
` depends on its input.

Notice that `(a : α) → β
` makes sense for any expression `β : Type`. When the value of `β
` depends on `a` (as does, for example, the expression `β a` in the previous paragraph), `(a : α) → β` denotes a dependent function type. When `β
` doesn't depend on `a`, `(a : α) → β` is no different from the type `α → β
`.  Indeed, in dependent type theory (and in Lean), `α → β
` is just notation for `(a : α) → β
` when `β
` does not depend on `a`.

Returning to the example of lists, you can use the command `#check` to inspect the type of the following `List
` functions.  The `@` symbol and the difference between the round and curly braces will be explained momentarily.

```lean
#check @List.cons
-- @List.cons : {α : Type u_1} → α → List α → List α
#check @List.nil
-- @List.nil : {α : Type u_1} → List α
#check @List.length
-- @List.length : {α : Type u_1} → List α → Nat
#check @List.append
-- @List.append : {α : Type u_1} → List α → List α → List α
```

Just as dependent function types `(a : α) → β a
` generalize the notion of a function type `α → β` by allowing `β` to depend on `a
`, dependent Cartesian product types `(a : α) × β a
` generalize the Cartesian product `α × β` in the same way. Dependent products are also called _sigma_ types, and you can also write them as `Σ a : α, β a
`. You can use `⟨a, b⟩
` or `Sigma.mk a b
` to create a dependent pair.  The `⟨` and `⟩` characters may be typed with `\langle` and `\rangle` or `\<` and `\>`, respectively.

```lean
universe u v

def f (α : Type u) (β : α → Type v) (a : α) (b : β a) : (a : α) × β a :=
  ⟨a, b⟩

def g (α : Type u) (β : α → Type v) (a : α) (b : β a) : Σ a : α, β a :=
  Sigma.mk a b

def h1 (x : Nat) : Nat :=
  (f Type (fun α => α) Nat x).2

#eval h1 5
-- 5

def h2 (x : Nat) : Nat :=
  (g Type (fun α => α) Nat x).2

#eval h2 5
-- 5
```

The functions `f` and `g` above denote the same function.
