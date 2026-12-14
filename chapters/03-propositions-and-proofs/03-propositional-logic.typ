#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "3.3. Propositional Logic")

#metadata(none) <propositional-logic>

Lean defines all the standard logical connectives and notation. The propositional connectives come with the following notation:

#table(
  columns: 4,
  table.header([ASCII], [Unicode], [Editor shortcut], [Definition]),
  [`True
`],
  [],
  [],
  [`True
`],
  [`False
`],
  [],
  [],
  [`False
`],
  [`Not
`],
  [`¬`],
  [`\not`, `\neg`],
  [`Not
`],
  [`/\`],
  [`∧`],
  [`\and`],
  [`And
`],
  [`\/`],
  [`∨`],
  [`\or`],
  [`Or
`],
  [`->`],
  [`→`],
  [`\to`, `\r`, `\imp`],
  [],
  [`<->`],
  [`↔`],
  [`\iff`, `\lr`],
  [`Iff
`],
)

They all take values in `Prop
`.

```lean
variable (p q : Prop)

#check p → q → p ∧ q
-- p → q → p ∧ q : Prop

#check ¬p → p ↔ False
-- ¬p → p ↔ False : Prop

#check p ∨ q → q ∨ p
-- p ∨ q → q ∨ p : Prop
```

The order of operations is as follows: unary negation `¬` binds most strongly, then `∧`, then `∨`, then `→`, and finally `↔`. For example, `a ∧ b → c ∨ d ∧ e
` means `(a ∧ b) → (c ∨ (d ∧ e))
`. Remember that `→` associates to the right (nothing changes now that the arguments are elements of `Prop
`, instead of some other `Type
`), as do the other binary connectives. So if we have `p q r : Prop`, the expression `p → q → r
` reads “if `p
`, then if `q
`, then `r
`.” This is just the “curried” form of `p ∧ q → r
`.

In the last chapter we observed that lambda abstraction can be viewed as an “introduction rule” for `→`. In the current setting, it shows how to “introduce” or establish an implication. Application can be viewed as an “elimination rule,” showing how to “eliminate” or use an implication in a proof. The other propositional connectives are defined in Lean's library, and are automatically imported. Each connective comes with its canonical introduction and elimination rules.

== Conjunction <conjunction>

The expression `And.intro h1 h2
` builds a proof of `p ∧ q
` using proofs `h1 : p` and `h2 : q`. It is common to describe `And.intro
` as the _and-introduction_ rule. In the next example we use `And.intro
` to create a proof of `p → q → p ∧ q
`.

```lean
variable (p q : Prop)

example (hp : p) (hq : q) : p ∧ q := And.intro hp hq

#check fun (hp : p) (hq : q) => And.intro hp hq
-- fun hp hq => ⟨hp, hq⟩ : p → q → p ∧ q
```

The `example` command states a theorem without naming it or storing it in the permanent context. Essentially, it just checks that the given term has the indicated type. It is convenient for illustration, and we will use it often.

The expression `And.left h
` creates a proof of `p
` from a proof `h : p ∧ q`. Similarly, `And.right h
` is a proof of `q
`. They are commonly known as the left and right _and-elimination_ rules.

```lean
variable (p q : Prop)

example (h : p ∧ q) : p := And.left h
example (h : p ∧ q) : q := And.right h
```

We can now prove `p ∧ q → q ∧ p
` with the following proof term.

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  And.intro (And.right h) (And.left h)
```

Notice that and-introduction and and-elimination are similar to the pairing and projection operations for the Cartesian product. The difference is that given `hp : p` and `hq : q`, `And.intro hp hq
` has type `p ∧ q : Prop
`, while given `a : α` and `b : β`, `Prod.mk a b
` has type `α × β : Type
`. `Prod
` cannot be used with `Prop
`s, and `And
` cannot be used with `Type
`s. The similarity between `∧` and `×` is another instance of the Curry-Howard isomorphism, but in contrast to implication and the function space constructor, `∧` and `×` are treated separately in Lean. With the analogy, however, the proof we have just constructed is similar to a function that swaps the elements of a pair.

We will see in #cross-link("/chapters/09-structures-and-records.typ")[Structures and Records] that certain types in Lean are _structures_, which is to say, the type is defined with a single canonical _constructor_ which builds an element of the type from a sequence of suitable arguments. For every `p q : Prop`, `p ∧ q
` is an example: the canonical way to construct an element is to apply `And.intro
` to suitable arguments `hp : p` and `hq : q`. Lean allows us to use _anonymous constructor_ notation `⟨arg1, arg2, ...⟩` in situations like these, when the relevant type is an inductive type and can be inferred from the context. In particular, we can often write `⟨hp, hq⟩
` instead of `And.intro hp hq
`:

```lean
variable (p q : Prop)
variable (hp : p) (hq : q)

#check (⟨hp, hq⟩ : p ∧ q)
-- ⟨hp, hq⟩ : p ∧ q
```

These angle brackets are obtained by typing `\<` and `\>`, respectively.

Lean provides another useful syntactic gadget. Given an expression `e
` of an inductive type `Foo
` (possibly applied to some arguments), the notation `e.bar
` is shorthand for `Foo.bar e
`. This provides a convenient way of accessing functions without opening a namespace.  For example, the following two expressions mean the same thing:

```lean
variable (xs : List Nat)

#check List.length xs
-- xs.length : Nat

#check xs.length
-- xs.length : Nat
```

As a result, given `h : p ∧ q`, we can write `h.left
` for `And.left h
` and `h.right
` for `And.right h
`. We can therefore rewrite the sample proof above conveniently as follows:

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p :=
  ⟨h.right, h.left⟩
```

There is a fine line between brevity and obfuscation, and omitting information in this way can sometimes make a proof harder to read. But for straightforward constructions like the one above, when the type of `h` and the goal of the construction are salient, the notation is clean and effective.

It is common to iterate constructions like “And.” Lean also allows you to flatten nested constructors that associate to the right, so that these two proofs are equivalent:

```lean
variable (p q : Prop)

example (h : p ∧ q) : q ∧ p ∧ q :=
  ⟨h.right, ⟨h.left, h.right⟩⟩

example (h : p ∧ q) : q ∧ p ∧ q :=
  ⟨h.right, h.left, h.right⟩
```

This is often useful as well.

== Disjunction <disjunction>

The expression `Or.intro_left q hp
` creates a proof of `p ∨ q
` from a proof `hp : p`. Similarly, `Or.intro_right p hq
` creates a proof for `p ∨ q
` using a proof `hq : q`. These are the left and right _or-introduction_ rules.

```lean
variable (p q : Prop)
example (hp : p) : p ∨ q := Or.intro_left q hp
example (hq : q) : p ∨ q := Or.intro_right p hq
```

The _or-elimination_ rule is slightly more complicated. The idea is that we can prove `r
` from `p ∨ q
`, by showing that `r
` follows from `p
` and that `r
` follows from `q
`.  In other words, it is a proof by cases. In the expression `Or.elim hpq hpr hqr
`, `Or.elim
` takes three arguments, `hpq : p ∨ q`, `hpr : p → r` and `hqr : q → r`, and produces a proof of `r
`. In the following example, we use `Or.elim
` to prove `p ∨ q → q ∨ p
`.

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  Or.elim h
    (fun hp : p =>
      show q ∨ p from Or.intro_right q hp)
    (fun hq : q =>
      show q ∨ p from Or.intro_left p hq)
```

In most cases, the first argument of `Or.intro_right
` and `Or.intro_left
` can be inferred automatically by Lean. Lean therefore provides `Or.inr
` and `Or.inl
` which can be viewed as shorthand for `Or.intro_right _
` and `Or.intro_left _
`. Thus the proof term above could be written more concisely:

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  Or.elim h (fun hp => Or.inr hp) (fun hq => Or.inl hq)
```

Notice that there is enough information in the full expression for Lean to infer the types of `hp` and `hq` as well.  But using the type annotations in the longer version makes the proof more readable, and can help catch and debug errors.

Because `Or
` has two constructors, we cannot use anonymous constructor notation. But we can still write `h.elim
` instead of `Or.elim h
`:

```lean
variable (p q r : Prop)

example (h : p ∨ q) : q ∨ p :=
  h.elim (fun hp => Or.inr hp) (fun hq => Or.inl hq)
```

Once again, you should exercise judgment as to whether such abbreviations enhance or diminish readability.

== Negation and Falsity <negation-and-falsity>

Negation, `¬p
`, is actually defined to be `p → False
`, so we obtain `¬p
` by deriving a contradiction from `p
`. Similarly, the expression `hnp hp
` produces a proof of `False
` from `hp : p` and `hnp : ¬p`. The next example uses both these rules to produce a proof of `(p → q) → ¬q → ¬p
`. (The symbol `¬` is produced by typing `\not` or `\neg`.)

```lean
variable (p q : Prop)

example (hpq : p → q) (hnq : ¬q) : ¬p :=
  fun hp : p =>
  show False from hnq (hpq hp)
```

The connective `False
` has a single elimination rule, `False.elim
`, which expresses the fact that anything follows from a contradiction. This rule is sometimes called _ex falso_ (short for _ex falso sequitur quodlibet_), or the _principle of explosion_.

```lean
variable (p q : Prop)

example (hp : p) (hnp : ¬p) : q := False.elim (hnp hp)
```

The arbitrary fact, `q
`, that follows from falsity is an implicit argument in `False.elim
` and is inferred automatically. This pattern, deriving an arbitrary fact from contradictory hypotheses, is quite common, and is represented by `absurd
`.

```lean
variable (p q : Prop)

example (hp : p) (hnp : ¬p) : q := absurd hp hnp
```

Here, for example, is a proof of `¬p → q → (q → p) → r
`:

```lean
variable (p q r : Prop)

example (hnp : ¬p) (hq : q) (hqp : q → p) : r :=
  absurd (hqp hq) hnp
```

Incidentally, just as `False
` has only an elimination rule, `True
` has only an introduction rule, `True.intro : True
`.  In other words, `True
` is simply true, and has a canonical proof, `True.intro
`.

== Logical Equivalence <logical-equivalence>

The expression `Iff.intro h1 h2
` produces a proof of `p ↔ q
` from `h1 : p → q` and `h2 : q → p`.  The expression `Iff.mp h
` produces a proof of `p → q
` from `h : p ↔ q`. Similarly, `Iff.mpr h
` produces a proof of `q → p
` from `h : p ↔ q`. Here is a proof of `p ∧ q ↔ q ∧ p
`:

```lean
variable (p q : Prop)

theorem and_swap : p ∧ q ↔ q ∧ p :=
  Iff.intro
    (fun h : p ∧ q =>
     show q ∧ p from And.intro (And.right h) (And.left h))
    (fun h : q ∧ p =>
     show p ∧ q from And.intro (And.right h) (And.left h))

#check and_swap p q
-- and_swap p q : p ∧ q ↔ q ∧ p

variable (h : p ∧ q)
example : q ∧ p := Iff.mp (and_swap p q) h
```

We can use the anonymous constructor notation to construct a proof of `p ↔ q
` from proofs of the forward and backward directions, and we can also use `.` notation with `mp` and `mpr`. The previous examples can therefore be written concisely as follows:

```lean
variable (p q : Prop)

theorem and_swap : p ∧ q ↔ q ∧ p :=
  ⟨ fun h => ⟨h.right, h.left⟩, fun h => ⟨h.right, h.left⟩ ⟩

example (h : p ∧ q) : q ∧ p := (and_swap p q).mp h
```
