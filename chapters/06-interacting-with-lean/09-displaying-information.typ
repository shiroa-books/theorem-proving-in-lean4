#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.9. Displaying Information")

#metadata(none) <displaying-information>

There are a number of ways in which you can query Lean for information about its current state and the objects and theorems that are available in the current context. You have already seen two of the most common ones, `#check` and `#eval`. Remember that `#check` is often used in conjunction with the `@` operator, which makes all of the arguments to a theorem or definition explicit. In addition, you can use the `#print` command to get information about any identifier. If the identifier denotes a definition or theorem, Lean prints the type of the symbol, and its definition. If it is a constant or an axiom, Lean indicates that fact, and shows the type.

```lean
-- examples with equality
#check Eq
-- Eq.{u_1} {α : Sort u_1} : α → α → Prop

#check @Eq
-- @Eq : {α : Sort u_1} → α → α → Prop

#check Eq.symm
-- Eq.symm.{u} {α : Sort u} {a b : α} (h : a = b) : b = a

#check @Eq.symm
-- @Eq.symm : ∀ {α : Sort u_1} {a b : α}, a = b → b = a

#print Eq.symm
/-
theorem Eq.symm.{u} : ∀ {α : Sort u} {a b : α}, a = b → b = a :=
fun {α} {a b} h => h ▸ rfl
-/

-- examples with And
#check And
-- And (a b : Prop) : Prop

#check And.intro
-- And.intro {a b : Prop} (left : a) (right : b) : a ∧ b

#check @And.intro
-- @And.intro : ∀ {a b : Prop}, a → b → a ∧ b

-- a user-defined function
def foo {α : Type u} (x : α) : α := x

#check foo
-- foo.{u} {α : Type u} (x : α) : α

#check @foo
-- @foo : {α : Type u_1} → α → α

#print foo
/-
def foo.{u} : {α : Type u} → α → α :=
fun {α} x => x
-/
```
