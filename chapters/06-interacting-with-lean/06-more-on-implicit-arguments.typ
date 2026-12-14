#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.6. More on Implicit Arguments")

#metadata(none) <more-on-implicit-arguments>

In #cross-link("/chapters/02-dependent-type-theory/09-implicit-arguments.typ")[Implicit Arguments], we saw that if Lean displays the type of a term `t
` as `{x : α} → β x
`, then the curly brackets indicate that `x` has been marked as an _implicit argument_ to `t
`. This means that whenever you write `t
`, a placeholder, or “hole,” is inserted, so that `t
` is replaced by `@t _
`. If you don't want that to happen, you have to write `@t
` instead.

Notice that implicit arguments are inserted eagerly. Suppose we define a function `f : (x : Nat) → {y : Nat} → (z : Nat) → Nat`. Then, when we write the expression `f 7
` without further arguments, it is parsed as `@f 7 _
`.

Lean offers a weaker annotation which specifies that a placeholder should only be added _before_ a subsequent explicit argument. It can be written with double braces, so the type of `f
` would be `f : (x : Nat) → {{y : Nat}} → (z : Nat) → Nat`. With this annotation, the expression `f 7
` would be parsed as is, whereas `f 7 3
` would be parsed as `@f 7 _ 3
`, just as it would be with the strong annotation. This annotation can also be written as `⦃y : Nat⦄`, where the Unicode brackets are entered as `\{{` and `\}}`, respectively.

To illustrate the difference, consider the following example, which shows that a reflexive euclidean relation is both symmetric and transitive.

```lean
def reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (a : α), r a a

def symmetric {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b : α}, r a b → r b a

def transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r b c → r a c

def Euclidean {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {a b c : α}, r a b → r a c → r b c

theorem th1 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : symmetric r :=
  fun {a b : α} =>
  fun (h : r a b) =>
  show r b a from euclr h (reflr _)

theorem th2 {α : Type u} {r : α → α → Prop}
            (symmr : symmetric r) (euclr : Euclidean r)
            : transitive r :=
  fun {a b c : α} =>
  fun (rab : r a b) (rbc : r b c) =>
  euclr (symmr rab) rbc

theorem th3 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : transitive r :=
 th2 (th1 reflr @euclr) @euclr

variable (r : α → α → Prop)
variable (euclr : Euclidean r)

#check euclr
-- euclr : r ?m.3 ?m.4 → r ?m.3 ?m.5 → r ?m.4 ?m.5
```

The results are broken down into small steps: `th1` shows that a relation that is reflexive and euclidean is symmetric, and `th2` shows that a relation that is symmetric and euclidean is transitive. Then `th3` combines the two results. But notice that we have to manually disable the implicit arguments in `euclr`, because otherwise too many implicit arguments are inserted. The problem goes away if we use weak implicit arguments:

```lean
def reflexive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ (a : α), r a a

def symmetric {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b : α}}, r a b → r b a

def transitive {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b c : α}}, r a b → r b c → r a c

def Euclidean {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ {{a b c : α}}, r a b → r a c → r b c

theorem th1 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : symmetric r :=
  fun {a b : α} =>
  fun (h : r a b) =>
  show r b a from euclr h (reflr _)

theorem th2 {α : Type u} {r : α → α → Prop}
            (symmr : symmetric r) (euclr : Euclidean r)
            : transitive r :=
  fun {a b c : α} =>
  fun (rab : r a b) (rbc : r b c) =>
  euclr (symmr rab) rbc

theorem th3 {α : Type u} {r : α → α → Prop}
            (reflr : reflexive r) (euclr : Euclidean r)
            : transitive r :=
  th2 (th1 reflr euclr) euclr

variable (r : α → α → Prop)
variable (euclr : Euclidean r)

#check euclr
-- euclr : Euclidean r
```

There is a third kind of implicit argument that is denoted with square brackets, `[` and `]`. These are used for type classes, as explained in the chapter on #cross-link("/chapters/10-type-classes.typ")[type classes].
