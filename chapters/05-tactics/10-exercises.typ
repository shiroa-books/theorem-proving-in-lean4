#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "5.10. Exercises")

+ Go back to the exercises in #cross-link("/chapters/03-propositions-and-proofs.typ")[Propositions and Proofs] and #cross-link("/chapters/04-quantifiers-and-equality.typ")[Quantifiers and Equality] and redo as many as you can now with tactic proofs, using also `rw` and `simp` as appropriate.
+ Use tactic combinators to obtain a one-line proof of the following:

```lean
example (p q r : Prop) (hp : p)
        : (p ∨ q ∨ r) ∧ (q ∨ p ∨ r) ∧ (q ∨ r ∨ p) := by
  sorry
```
