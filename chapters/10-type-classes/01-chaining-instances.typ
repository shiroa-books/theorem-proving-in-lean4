#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10.1. Chaining Instances")

#metadata(none) <chaining-instances>

If that were the extent of type class inference, it would not be all that impressive; it would be simply a mechanism of storing a list of instances for the elaborator to find in a lookup table. What makes type class inference powerful is that one can _chain_ instances. That is, an instance declaration can in turn depend on an implicit instance of a type class. This causes class inference to chain through instances recursively, backtracking when necessary, in a Prolog-like search.

For example, the following definition shows that if two types `α` and `β` are inhabited, then so is their product:

```lean
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)
```

With this added to the earlier instance declarations, type class instance can infer, for example, a default element of `Nat × Bool
`:

```lean
instance [Inhabited α] [Inhabited β] : Inhabited (α × β) where
  default := (default, default)

#eval (default : Nat × Bool)
-- (0, true)
```

Similarly, we can inhabit type function with suitable constant functions:

```lean
instance [Inhabited β] : Inhabited (α → β) where
  default := fun _ => default
```

As an exercise, try defining default instances for other types, such as `List
` and `Sum
` types.

The Lean standard library contains the definition `inferInstance`. It has type `{α : Sort u} → [i : α] → α
`, and is useful for triggering the type class resolution procedure when the expected type is an instance.

```lean
#check (inferInstance : Inhabited Nat)
-- inferInstance : Inhabited Nat

def foo : Inhabited (Nat × Nat) :=
  inferInstance

theorem ex : foo.default = (default, default) :=
  rfl
```

You can use the command `#print` to inspect how simple `inferInstance` is.

```lean
#print inferInstance
/-
@[reducible] def inferInstance.{u} : {α : Sort u} → [i : α] → α :=
fun {α} [i : α] => i
-/
```
