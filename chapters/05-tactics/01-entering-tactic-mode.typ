#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "5.1. Entering Tactic Mode")

#metadata(none) <entering-tactic-mode>

Conceptually, stating a theorem or introducing a `have` statement creates a goal, namely, the goal of constructing a term with the expected type. For example, the following creates the goal of constructing a term of type `p ∧ q ∧ p`, in a context with constants `p q : Prop`, `hp : p` and `hq : q`:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  sorry
```

You can write this goal as follows:

```lean
p : Prop
q : Prop
hp : p
hq : q
⊢ p ∧ q ∧ p
```

Indeed, if you replace the “sorry” by an underscore in the example above, Lean will report that it is exactly this goal that has been left unsolved.

Ordinarily, you meet such a goal by writing an explicit term. But wherever a term is expected, Lean allows us to insert instead a `by <tactics>` block, where `<tactics>` is a sequence of commands, separated by semicolons or line breaks. You can prove the theorem above in that way:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p :=
  by apply And.intro
     exact hp
     apply And.intro
     exact hq
     exact hp
```

We often put the `by` keyword on the preceding line, and write the example above as:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  exact hp
  apply And.intro
  exact hq
  exact hp
```

The `apply` tactic applies an expression, viewed as denoting a function with zero or more arguments. It unifies the conclusion with the expression in the current goal, and creates new goals for the remaining arguments, provided that no later arguments depend on them. In the example above, the command `apply And.intro` yields two subgoals:

```lean
case left
p : Prop
q : Prop
hp : p
hq : q
⊢ p

case right
p : Prop
q : Prop
hp : p
hq : q
⊢ q ∧ p
```

The first goal is met with the command `exact hp`. The `exact` command is just a variant of `apply` which signals that the expression given should fill the goal exactly. It is good form to use it in a tactic proof, since its failure signals that something has gone wrong. It is also more robust than `apply`, since the elaborator takes the expected type, given by the target of the goal, into account when processing the expression that is being applied. In this case, however, `apply` would work just as well.

You can see the resulting proof term with the `#print` command:

```lean
#print test
/-
theorem test : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
fun p q hp hq => ⟨hp, ⟨hq, hp⟩⟩
-/
```

You can write a tactic script incrementally. In VS Code, you can open a window to display messages by pressing `Ctrl`, and that window will then show you the current goal whenever the cursor is in a tactic block. If the proof is incomplete, the token `by` is decorated with a red squiggly line, and the error message contains the remaining goals.

Tactic commands can take compound expressions, not just single identifiers. The following is a shorter version of the preceding proof:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp
  exact And.intro hq hp
```

Unsurprisingly, it produces exactly the same proof term:

```lean
#print test
/-
theorem test : ∀ (p q : Prop), p → q → p ∧ q ∧ p :=
fun p q hp hq => ⟨hp, ⟨hq, hp⟩⟩
-/
```

Multiple tactic applications can be written in a single line by concatenating with a semicolon.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro hp; exact And.intro hq hp
```

Tactics that may produce multiple subgoals often tag them. For example, the tactic `apply And.intro` tagged the first subgoal as `case left
p : Prop
q : Prop
hp : p
hq : q
⊢ p`, and the second as `case right
p : Prop
q : Prop
hp : p
hq : q
⊢ q ∧ p`. In the case of the `apply` tactic, the tags are inferred from the parameters' names used in the `And.intro` declaration. You can structure your tactics using the notation `case`` <tag> => <tactics>`. The following is a structured version of our first tactic proof in this chapter.

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case left => exact hp
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
```

You can solve the subgoal `case right
p : Prop
q : Prop
hp : p
hq : q
⊢ q ∧ p` before `case left
p : Prop
q : Prop
hp : p
hq : q
⊢ p` using the `case` notation:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  case right =>
    apply And.intro
    case left => exact hq
    case right => exact hp
  case left => exact hp
```

Note that Lean hides the other goals inside the `case` block. After `case left =>`, the proof state is:

```lean
p : Prop
q : Prop
hp : p
hq : q
⊢ q
```

We say that `case` is “focusing” on the selected goal.  Moreover, Lean flags an error if the selected goal is not fully solved at the end of the `case` block.

For simple subgoals, it may not be worth selecting a subgoal using its tag, but you may still want to structure the proof. Lean also provides the “bullet” notation `. <tactics>` (or `· <tactics>`) for structuring proofs:

```lean
theorem test (p q : Prop) (hp : p) (hq : q) : p ∧ q ∧ p := by
  apply And.intro
  . exact hp
  . apply And.intro
    . exact hq
    . exact hp
```
