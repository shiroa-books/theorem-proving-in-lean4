#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.13. Implicit Lambdas")

#metadata(none) <implicit-lambdas>

When the expected type of an expression is a function that is awaiting implicit arguments, the elaborator automatically introduces the corresponding lambdas. For example, `pure`'s type states that the first argument is an implicit type `α`, but `ReaderT.pure`'s first argument is the reader monad's context type `ρ`. It is automatically surrounded with a `fun`` {α} => ...`, which allows the elaborator to correctly fill in the implicit arguments in the body.

```lean
instance : Monad (ReaderT ρ m) where
  pure := ReaderT.pure
  bind := ReaderT.bind
```

Users can disable the implicit lambda feature by using `@` or writing a lambda expression with `{}` or `[]` binder annotations.  Here are few examples

```lean
def id1 : {α : Type} → α → α :=
  fun x => x

def listId : List ({α : Type} → α → α) :=
  (fun x => x) :: []

-- In this example, implicit lambda introduction has been disabled because
-- we use `@` before {kw}`fun`
def id2 : {α : Type} → α → α :=
  @fun α (x : α) => id1 x

def id3 : {α : Type} → α → α :=
  @fun α x => id1 x

def id4 : {α : Type} → α → α :=
  fun x => id1 x

-- In this example, implicit lambda introduction has been disabled
-- because we used the binder annotation `{...}`
def id5 : {α : Type} → α → α :=
  fun {α} x => id1 x
```
