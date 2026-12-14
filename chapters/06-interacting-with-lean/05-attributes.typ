#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.5. Attributes")

#metadata(none) <attributes>

The main function of Lean is to translate user input to formal expressions that are checked by the kernel for correctness and then stored in the environment for later use. But some commands have other effects on the environment, either assigning attributes to objects in the environment, defining notation, or declaring instances of type classes, as described in the chapter on #cross-link("/chapters/10-type-classes.typ")[type classes]. Most of these commands have global effects, which is to say, they remain in effect not only in the current file, but also in any file that imports it. However, such commands often support the `local` modifier, which indicates that they only have effect until the current `section` or `namespace` is closed, or until the end of the current file.

In #cross-link("/chapters/05-tactics/07-using-the-simplifier.typ")[Using the Simplifier], we saw that theorems can be annotated with the `[simp]` attribute, which makes them available for use by the simplifier. The following example defines the prefix relation on lists, proves that this relation is reflexive, and assigns the `[simp]` attribute to that theorem.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
  ∃ t, l₁ ++ t = l₂

@[simp] theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp
```

The simplifier then proves `isPrefix [1, 2, 3] [1, 2, 3]` by rewriting it to `True
`.

One can also assign the attribute any time after the definition takes place:

```lean
theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

attribute [simp] List.isPrefix_self
```

In all these cases, the attribute remains in effect in any file that imports the one in which the declaration occurs. Adding the `local` modifier restricts the scope:

```lean
section

theorem List.isPrefix_self (as : List α) : isPrefix as as :=
  ⟨[], by simp⟩

attribute [local simp] List.isPrefix_self

example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp

end

/-- error: `simp` made no progress -/
#guard_msgs in
example : isPrefix [1, 2, 3] [1, 2, 3] := by
  simp
```

For another example, we can use the `instance` command to assign the notation `≤` to the `isPrefix` relation. That command, which will be explained in the chapter on #cross-link("/chapters/10-type-classes.typ")[type classes], works by assigning an `[instance]` attribute to the associated definition.

```lean
def isPrefix (l₁ : List α) (l₂ : List α) : Prop :=
  ∃ t, l₁ ++ t = l₂

instance : LE (List α) where
  le := isPrefix

theorem List.isPrefix_self (as : List α) : as ≤ as :=
  ⟨[], by simp⟩
```

That assignment can also be made local:

```lean
abbrev instLe : LE (List α) :=
  { le := isPrefix }

section
attribute [local instance] instLe

example (as : List α) : as ≤ as :=
  ⟨[], by simp⟩

end

/--
error: failed to synthesize instance of type class
  LE (List α)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (as : List α) : as ≤ as :=
  ⟨[], by simp⟩
```

In #cross-link("/chapters/06-interacting-with-lean/07-notation.typ")[Notation] below, we will discuss Lean's mechanisms for defining notation, and see that they also support the `local` modifier. However, in #cross-link("/chapters/06-interacting-with-lean/10-setting-options.typ")[Setting Options], we will discuss Lean's mechanisms for setting options, which does _not_ follow this pattern: options can _only_ be set locally, which is to say, their scope is always restricted to the current section or current file.
