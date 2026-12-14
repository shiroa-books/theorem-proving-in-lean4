#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.9. Implicit Arguments")

#metadata(none) <implicit-arguments>

Suppose we have an implementation of lists as:

```lean
#check Lst
-- Lst.{u} (α : Type u) : Type u
#check Lst.cons
-- Lst.cons.{u} (α : Type u) (a : α) (as : Lst α) : Lst α
#check Lst.nil
-- Lst.nil.{u} (α : Type u) : Lst α
#check Lst.append
-- Lst.append.{u} (α : Type u) (as bs : Lst α) : Lst α
```

Then, you can construct lists of `Nat
` as follows:

```lean
#check Lst.cons Nat 0 (Lst.nil Nat)
-- Lst.cons Nat 0 (Lst.nil Nat) : Lst Nat

def as : Lst Nat := Lst.nil Nat
def bs : Lst Nat := Lst.cons Nat 5 (Lst.nil Nat)

#check Lst.append Nat as bs
-- Lst.append Nat as bs : Lst Nat
```

Because the constructors are polymorphic over types, we have to insert the type `Nat
` as an argument repeatedly. But this information is redundant: one can infer the argument `α` in `Lst.cons Nat 5 (Lst.nil Nat)` from the fact that the second argument, `5`, has type `Nat
`. One can similarly infer the argument in `Lst.nil Nat`, not from anything else in that expression, but from the fact that it is sent as an argument to the function `Lst.cons`, which expects an element of type `Lst α
` in that position.

This is a central feature of dependent type theory: terms carry a lot of information, and often some of that information can be inferred from the context. In Lean, one uses an underscore, `_`, to specify that the system should fill in the information automatically. This is known as an “implicit argument.”

```lean
#check Lst.cons _ 0 (Lst.nil _)
-- Lst.cons Nat 0 (Lst.nil Nat) : Lst Nat

def as : Lst Nat := Lst.nil _
def bs : Lst Nat := Lst.cons _ 5 (Lst.nil _)

#check Lst.append _ as bs
-- Lst.append Nat as bs : Lst Nat
```

It is still tedious, however, to type all these underscores. When a function takes an argument that can generally be inferred from context, Lean allows you to specify that this argument should, by default, be left implicit. This is done by putting the arguments in curly braces, as follows:

```lean
universe u
def Lst (α : Type u) : Type u := List α

def Lst.cons {α : Type u} (a : α) (as : Lst α) : Lst α := List.cons a as
def Lst.nil {α : Type u} : Lst α := List.nil
def Lst.append {α : Type u} (as bs : Lst α) : Lst α := List.append as bs

#check Lst.cons 0 Lst.nil
-- Lst.cons 0 Lst.nil : Lst Nat

def as : Lst Nat := Lst.nil
def bs : Lst Nat := Lst.cons 5 Lst.nil

#check Lst.append as bs
-- as.append bs : Lst Nat
```

All that has changed are the braces around `α : Type u` in the declaration of the variables. We can also use this device in function definitions:

```lean
universe u
def ident {α : Type u} (x : α) := x
```

Checking the type of `ident` requires wrapping it in parentheses to avoid having its signature shown:

```lean
#check (ident)
-- ident : ?m.1 → ?m.1
#check ident 1
-- ident 1 : Nat
#check ident "hello"
-- ident "hello" : String
#check @ident
-- @ident : {α : Type u_1} → α → α
```

The makes the first argument to `ident` implicit. Notationally, this hides the specification of the type, making it look as though `ident` simply takes an argument of any type. In fact, the function `id
` is defined in the standard library in exactly this way. We have chosen a nontraditional name here only to avoid a clash of names.

Variables can also be specified as implicit when they are declared with the `variable` command:

```lean
universe u

section
  variable {α : Type u}
  variable (x : α)
  def ident := x
end

#check ident
-- ident.{u} {α : Type u} (x : α) : α
#check ident 4
-- ident 4 : Nat
#check ident "hello"
-- ident "hello" : String
```

This definition of `ident` here has the same effect as the one above.

Lean has very complex mechanisms for instantiating implicit arguments, and we will see that they can be used to infer function types, predicates, and even proofs. The process of instantiating these “holes,” or “placeholders,” in a term is often known as _elaboration_. The presence of implicit arguments means that at times there may be insufficient information to fix the meaning of an expression precisely. An expression like `id
` or `List.nil
` is said to be _polymorphic_, because it can take on different meanings in different contexts.

One can always specify the type `T
` of an expression `e
` by writing `(e : T)
`. This instructs Lean's elaborator to use the value `T
` as the type of `e
` when trying to resolve implicit arguments. In the second pair of examples below, this mechanism is used to specify the desired types of the expressions `id
` and `List.nil
`:

```lean
#check (List.nil)
-- [] : List ?m.1
#check (id)
-- id : ?m.1 → ?m.1

#check (List.nil : List Nat)
-- [] : List Nat
#check (id : Nat → Nat)
-- id : Nat → Nat
```

Numerals are overloaded in Lean, but when the type of a numeral cannot be inferred, Lean assumes, by default, that it is a natural number. So the expressions in the first two `#check` commands below are elaborated in the same way, whereas the third `#check` command interprets `2
` as an integer.

```lean
#check 2
-- 2 : Nat
#check (2 : Nat)
-- 2 : Nat
#check (2 : Int)
-- 2 : Int
```

Sometimes, however, we may find ourselves in a situation where we have declared an argument to a function to be implicit, but now want to provide the argument explicitly. If `foo
` is such a function, the notation `@foo
` denotes the same function with all the arguments made explicit.

```lean
#check @id
-- @id : {α : Sort u_1} → α → α
#check @id Nat
-- id : Nat → Nat
#check @id Bool
-- id : Bool → Bool

#check @id Nat 1
-- id 1 : Nat
#check @id Bool true
-- id true : Bool
```

Notice that now the first `#check` command gives the type of the identifier, `id`, without inserting any placeholders. Moreover, the output indicates that the first argument is implicit.
