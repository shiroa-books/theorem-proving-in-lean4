#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "9. Structures and Records", is-chapter: true)

#metadata(none) <structures-and-records>

We have seen that Lean's foundational system includes inductive types. We have, moreover, noted that it is a remarkable fact that it is possible to construct a substantial edifice of mathematics based on nothing more than the type universes, dependent arrow types, and inductive types; everything else follows from those. The Lean standard library contains many instances of inductive types (e.g., `Nat
`, `Prod
`, `List
`), and even the logical connectives are defined using inductive types.

Recall that a non-recursive inductive type that contains only one constructor is called a _structure_ or _record_. The product type is a structure, as is the dependent product (Sigma) type. In general, whenever we define a structure `S`, we usually define _projection_ functions that allow us to “destruct” each instance of `S` and retrieve the values that are stored in its fields. The functions `Prod.fst
` and `Prod.snd
`, which return the first and second elements of a pair, are examples of such projections.

When writing programs or formalizing mathematics, it is not uncommon to define structures containing many fields. The `structure` command, available in Lean, provides infrastructure to support this process. When we define a structure using this command, Lean automatically generates all the projection functions. The `structure` command also allows us to define new structures based on previously defined ones. Moreover, Lean provides convenient notation for defining instances of a given structure.
