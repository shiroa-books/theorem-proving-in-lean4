#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "11.4. Other tactics inside conversion mode")

#metadata(none) <other-tactics-inside-conversion-mode>

- `arg`` i` enter the `i`-th nondependent explicit argument of an application.

  ```lean
  example (a b c : Nat) : a * (b * c) = a * (c * b) := by
    conv =>
      lhs
      arg 2
      rw [Nat.mul_comm]
  ```
- `args` is an alternative name for `congr`.
- `simp` applies the simplifier to the current goal. It supports the same options available in regular tactic mode.

  ```lean
  def f (x : Nat) :=
    if x > 0 then x + 1 else x + 2

  example (g : Nat → Nat)
      (h₁ : g x = x + 1) (h₂ : x > 0) :
      g x = f x := by
    conv =>
      rhs
      simp [f, h₂]
    exact h₁
  ```
- `enter`` [1, x, 2, y]` iterate `arg` and `intro` with the given arguments.
- `done` fail if there are unsolved goals.
- `trace_state` display the current tactic state.
- `whnf` put term in weak head normal form.
- `tactic`` => <tactic sequence>` go back to regular tactic mode. This is useful for discharging goals not supported by `conv` mode, and applying custom congruence and extensionality lemmas.

  ```lean
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
      arg 1
      rw [h₁]
      . skip
      . tactic =>
         exact h₂
  ```
- `apply`` <term>` is syntax sugar for `tactic`` => apply <term>`.

  ```lean
  example (g : Nat → Nat → Nat)
          (h₁ : ∀ x, x ≠ 0 → g x x = 1)
          (h₂ : x ≠ 0)
          : g x x + x = 1 + x := by
    conv =>
      lhs
      arg 1
      rw [h₁]
      . skip
      . apply h₂
  ```
