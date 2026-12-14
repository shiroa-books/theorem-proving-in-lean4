#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "12.5. Choice")

#metadata(none) <choice>

To state the final axiom defined in the standard library, we need the `Nonempty` type, which is defined as follows:

Because `Nonempty α
` has type `Prop
` and its constructor contains data, it can only eliminate to `Prop
`. In fact, `Nonempty α
` is equivalent to `∃ x : α, True
`:

```lean
example (α : Type u) : Nonempty α ↔ ∃ x : α, True :=
  Iff.intro (fun ⟨a⟩ => ⟨a, trivial⟩) (fun ⟨a, h⟩ => ⟨a⟩)
```

Our axiom of choice is now expressed simply as follows:

Given only the assertion `h
` that `α
` is nonempty, `choice h
` magically produces an element of `α
`. Of course, this blocks any meaningful computation: by the interpretation of `Prop
`, `h
` contains no information at all as to how to find such an element.

This is found in the `Classical` namespace, so the full name of the theorem is `Classical.choice
`. The choice principle is equivalent to the principle of *indefinite description*, which can be expressed with subtypes as follows:

Because it depends on `choice
`, Lean cannot generate executable code for `indefiniteDescription
`, and so requires us to mark the definition as `noncomputable`. Also in the `Classical` namespace, the function `choose
` and the property `choose_spec
` decompose the two parts of the output of `indefiniteDescription
`:

The `choice
` principle also erases the distinction between the property of being `Nonempty
` and the more constructive property of being `Inhabited
`:

```lean
noncomputable def inhabited_of_nonempty (h : Nonempty α) : Inhabited α :=
  choice (let ⟨a⟩ := h; ⟨⟨a⟩⟩)
```

In the next section, we will see that `propext
`, `funext
`, and `choice`, taken together, imply the law of the excluded middle and the decidability of all propositions. Using those, one can strengthen the principle of indefinite description as follows:

Assuming the ambient type `α` is nonempty, `strongIndefiniteDescription`` ``p` produces an element of `α` satisfying `p` if there is one. The data component of this definition is conventionally known as *Hilbert's epsilon function*:
