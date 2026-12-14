#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "3.2. Working with Propositions as Types")

#metadata(none) <working-with-propositions-as-types>

In the propositions-as-types paradigm, theorems involving only `→` can be proved using lambda abstraction and application. In Lean, the `theorem` command introduces a new theorem:

```lean
set_option linter.unusedVariables false
---
variable {p : Prop}
variable {q : Prop}

theorem t1 : p → q → p := fun hp : p => fun hq : q => hp
```

Compare this proof to the expression `fun x : α => fun y : β => x
` of type `α → β → α
`, where `α
` and `β
` are data types. This describes the function that takes arguments `x` and `y` of type `α
` and `β
`, respectively, and returns `x`. The proof of `t1
` has the same form, the only difference being that `p
` and `q
` are elements of `Prop
` rather than `Type
`. Intuitively, our proof of `p → q → p
` assumes `p
` and `q
` are true, and uses the first hypothesis (trivially) to establish that the conclusion, `p
`, is true.

Note that the `theorem` command is really a version of the `def` command: under the propositions and types correspondence, proving the theorem `p → q → p
` is really the same as defining an element of the associated type. To the kernel type checker, there is no difference between the two.

There are a few pragmatic differences between definitions and theorems, however. In normal circumstances, it is never necessary to unfold the “definition” of a theorem; by proof irrelevance, any two proofs of that theorem are definitionally equal. Once the proof of a theorem is complete, typically we only need to know that the proof exists; it doesn't matter what the proof is. In light of that fact, Lean tags proofs as _irreducible_, which serves as a hint to the parser (more precisely, the _elaborator_) that there is generally no need to unfold them when processing a file. In fact, Lean is generally able to process and check proofs in parallel, since assessing the correctness of one proof does not require knowing the details of another. Additionally, #cross-link("/chapters/02-dependent-type-theory/06-variables-and-sections.typ")[section variables] that are referred to in the body of a definition are automatically added as parameters, but only the variables referred to in a theorem's type are added. This is because the way in which a statement is proved should not influence the statement that is being proved.

As with definitions, the `#print` command will show you the proof of a theorem:

```lean
theorem t1 : p → q → p := fun hp : p => fun hq : q => hp

#print t1
/-
theorem t1 : ∀ {p q : Prop}, p → q → p :=
fun {p q} hp hq => hp
-/
```

Notice that the lambda abstractions `hp : p` and `hq : q` can be viewed as temporary assumptions in the proof of `t1
`.  Lean also allows us to specify the type of the final term `hp`, explicitly, with a `show` statement:

```lean
theorem t1 : p → q → p :=
  fun hp : p =>
  fun hq : q =>
  show p from hp
```

Adding such extra information can improve the clarity of a proof and help detect errors when writing a proof. The `show` command does nothing more than annotate the type, and, internally, all the presentations of `t1` that we have seen produce the same term.

As with ordinary definitions, we can move the lambda-abstracted variables to the left of the colon:

```lean
theorem t1 (hp : p) (hq : q) : p := hp

#print t1
/-
theorem t1 : ∀ {p q : Prop}, p → q → p :=
fun {p q} hp hq => hp
-/
```

We can use the theorem `t1` just as a function application:

```lean
theorem t1 (hp : p) (hq : q) : p := hp

axiom hp : p

theorem t2 : q → p := t1 hp
```

The `axiom` declaration postulates the existence of an element of the given type and may compromise logical consistency. For example, we can use it to postulate that the empty type `False
` has an element:

```lean
axiom unsound : False
-- Everything follows from false
theorem ex : 1 = 0 :=
  False.elim unsound
```

Declaring an “axiom” `hp : p` is tantamount to declaring that `p
` is true, as witnessed by `hp
`. Applying the theorem `t1 : p → q → p` to the fact `hp : p` that `p
` is true yields the theorem `t1 hp : q → p
`.

Recall that we can also write theorem `t1` as follows:

```lean
theorem t1 {p q : Prop} (hp : p) (hq : q) : p := hp

#print t1
/-
theorem t1 : ∀ {p q : Prop}, p → q → p :=
fun {p q} hp hq => hp
-/
```

The type of `t1` is now `∀ {p q : Prop}, p → q → p
`. We can read this as the assertion “for every pair of propositions `p
`` ``q
`, we have `p → q → p
`.” For example, we can move all parameters to the right of the colon:

```lean
theorem t1 : ∀ {p q : Prop}, p → q → p :=
  fun {p q : Prop} (hp : p) (hq : q) => hp
```

If `p
` and `q
` have been declared as #cross-link("/chapters/02-dependent-type-theory/06-variables-and-sections.typ")[variables], Lean will generalize them for us automatically:

```lean
variable {p q : Prop}

theorem t1 : p → q → p := fun (hp : p) (hq : q) => hp
```

When we generalize `t1` in such a way, we can then apply it to different pairs of propositions, to obtain different instances of the general theorem.

```lean
theorem t1 (p q : Prop) (hp : p) (hq : q) : p := hp

variable (p q r s : Prop)

#check t1 p q
-- t1 p q : p → q → p
#check t1 r s
-- t1 r s : r → s → r
#check t1 (r → s) (s → r)
-- t1 (r → s) (s → r) : (r → s) → (s → r) → r → s

variable (h : r → s)

#check t1 (r → s) (s → r) h
-- t1 (r → s) (s → r) h : (s → r) → r → s
```

Once again, using the propositions-as-types correspondence, the variable `h` of type `r → s` can be viewed as the hypothesis, or premise, that `r → s` holds.

As another example, let us consider the composition function discussed in the last chapter, now with propositions instead of types.

```lean
variable (p q r s : Prop)

theorem t2 (h₁ : q → r) (h₂ : p → q) : p → r :=
  fun h₃ : p =>
  show r from h₁ (h₂ h₃)
```

As a theorem of propositional logic, what does `t2` say?

Note that it is often useful to use numeric Unicode subscripts, entered as `\0`, `\1`, `\2`, ..., for hypotheses, as we did in this example.
