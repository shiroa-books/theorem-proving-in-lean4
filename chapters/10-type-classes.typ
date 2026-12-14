#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10. Type Classes", is-chapter: true)

#metadata(none) <type-classes>

Type classes were introduced as a principled way of enabling ad-hoc polymorphism in functional programming languages. We first observe that it would be easy to implement an ad-hoc polymorphic function (such as addition) if the function simply took the type-specific implementation of addition as an argument and then called that implementation on the remaining arguments. For example, suppose we declare a structure in Lean to hold implementations of addition.

```lean
structure Add (α : Type) where
  add : α → α → α

#check @Add.add
-- @Add.add : {α : Type} → Add α → α → α → α
```

In the above Lean code, the field `add` has type `Add.add : {α : Type} → Add α → α → α → α
` where the curly braces around the type `α` mean that it is an implicit argument. We could implement `double` by:

```lean
def double (s : Add α) (x : α) : α :=
  s.add x x

#eval double { add := Nat.add } 10
-- 20

#eval double { add := Nat.mul } 10
-- 100

#eval double { add := Int.add } 10
-- 20
```

Note that you can double a natural number `n
` by `double { add := Nat.add } n
`. Of course, it would be highly cumbersome for users to manually pass the implementations around in this way. Indeed, it would defeat most of the potential benefits of ad-hoc polymorphism.

The main idea behind type classes is to make arguments such as `Add α` implicit, and to use a database of user-defined instances to synthesize the desired instances automatically through a process known as typeclass resolution. In Lean, by changing `structure` to `class` in the example above, the type of `Add.add` becomes:

```lean
class Add (α : Type) where
  add : α → α → α

#check @Add.add
-- @Add.add : {α : Type} → [self : Add α] → α → α → α
```

where the square brackets indicate that the argument of type `Add α` is _instance implicit_, i.e. that it should be synthesized using typeclass resolution. This version of `add` is the Lean analogue of the Haskell term `add :: Add a => a -> a -> a`. Similarly, we can register instances by:

```lean
instance : Add Nat where
  add := Nat.add

instance : Add Int where
  add := Int.add

instance : Add Float where
  add := Float.add
```

Then for `n : Nat` and `m : Nat`, the term `Add.add n m
` triggers typeclass resolution with the goal of `Add Nat
`, and typeclass resolution will synthesize the instance for `Nat
` above. We can now reimplement `double` using an instance implicit by:

```lean
def double [Add α] (x : α) : α :=
  Add.add x x

#check @double
-- @double : {α : Type} → [Add α] → α → α

#eval double 10
-- 20

#eval double (10 : Int)
-- 20

#eval double (7 : Float)
-- 14.000000

#eval double (239.0 + 2)
-- 482.000000
```

In general, instances may depend on other instances in complicated ways. For example, you can declare an instance stating that if `α` has addition, then `Array α` has addition:

```lean
instance [Add α] : Add (Array α) where
  add x y := Array.zipWith (· + ·) x y

#eval Add.add #[1, 2] #[3, 4]
-- #[4, 6]

#eval #[1, 2] + #[3, 4]
-- #[4, 6]
```

Note that `(· + ·)` is notation for `fun x y => x + y
` in Lean.

The example above demonstrates how type classes are used to overload notation. Now, we explore another application. We often need an arbitrary element of a given type. Recall that types may not have any elements in Lean. It often happens that we would like a definition to return an arbitrary element in a “corner case.” For example, we may like the expression `head xs
` to be of type `α
` when `xs
` is of type `List α
`. Similarly, many theorems hold under the additional assumption that a type is not empty. For example, if `α
` is a type, `∃ x : α, x = x
` is true only if `α
` is not empty. The standard library defines a type class `Inhabited
` to enable type class inference to infer a “default” element of an inhabited type. Let us start with the first step of the program above, declaring an appropriate class:

```lean
class Inhabited (α : Type u) where
  default : α

#check @Inhabited.default
-- @Inhabited.default : {α : Type u_1} → [self : Inhabited α] → α
```

Note `Inhabited.default` doesn't have any explicit arguments.

An element of the class `Inhabited α
` is simply an expression of the form `Inhabited.mk x
`, for some element `x : α`. The projection `Inhabited.default
` will allow us to “extract” such an element of `α
` from an element of `Inhabited α
`. Now we populate the class with some instances:

```lean
instance : Inhabited Bool where
  default := true

instance : Inhabited Nat where
  default := 0

instance : Inhabited Unit where
  default := ()

instance : Inhabited Prop where
  default := True

#eval (Inhabited.default : Nat)
-- 0

#eval (Inhabited.default : Bool)
-- true
```

You can use the command `export` to create the alias `default
` for `Inhabited.default
`.

```lean
export Inhabited (default)

#eval (default : Nat)
-- 0

#eval (default : Bool)
-- true
```
