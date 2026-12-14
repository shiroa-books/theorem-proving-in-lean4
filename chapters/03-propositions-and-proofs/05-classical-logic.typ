#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "3.5. Classical Logic")

#metadata(none) <classical-logic>

The introduction and elimination rules we have seen so far are all constructive, which is to say, they reflect a computational understanding of the logical connectives based on the propositions-as-types correspondence. Ordinary classical logic adds to this the law of the excluded middle, `p ∨ ¬p
`. To use this principle, you have to open the classical namespace.

```lean
open Classical

variable (p : Prop)

#check em p
-- em p : p ∨ ¬p
```

Intuitively, the constructive “Or” is very strong: asserting `p ∨ q
` amounts to knowing which is the case. If `RH
` represents the Riemann hypothesis, a classical mathematician is willing to assert `RH ∨ ¬RH
`, even though we cannot yet assert either disjunct.

One consequence of the law of the excluded middle is the principle of double-negation elimination:

```lean
open Classical

theorem dne {p : Prop} (h : ¬¬p) : p :=
  Or.elim (em p)
    (fun hp : p => hp)
    (fun hnp : ¬p => absurd hnp h)
```

Double-negation elimination allows one to prove any proposition, `p
`, by assuming `¬p
` and deriving `False
`, because that amounts to proving `¬¬p
`. In other words, double-negation elimination allows one to carry out a proof by contradiction, something which is not generally possible in constructive logic. As an exercise, you might try proving the converse, that is, showing that `em
` can be proved from `dne
`.

The classical axioms also give you access to additional patterns of proof that can be justified by appeal to `em
`.  For example, one can carry out a proof by cases:

```lean
open Classical
variable (p : Prop)

example (h : ¬¬p) : p :=
  byCases
    (fun h1 : p => h1)
    (fun h1 : ¬p => absurd h1 h)
```

Or you can carry out a proof by contradiction:

```lean
open Classical
variable (p : Prop)

example (h : ¬¬p) : p :=
  byContradiction
    (fun h1 : ¬p =>
     show False from h h1)
```

If you are not used to thinking constructively, it may take some time for you to get a sense of where classical reasoning is used.  It is needed in the following example because, from a constructive standpoint, knowing that `p
` and `q
` are not both true does not necessarily tell you which one is false:

```lean
example (h : ¬(p ∧ q)) : ¬p ∨ ¬q :=
  Or.elim (em p)
    (fun hp : p =>
      Or.inr
        (show ¬q from
          fun hq : q =>
          h ⟨hp, hq⟩))
    (fun hp : ¬p =>
      Or.inl hp)
```

We will see later that there _are_ situations in constructive logic where principles like excluded middle and double-negation elimination are permissible, and Lean supports the use of classical reasoning in such contexts without relying on excluded middle.

The full list of axioms that are used in Lean to support classical reasoning are discussed in #cross-link("/chapters/12-axioms-and-computation.typ")[Axioms and Computation].
