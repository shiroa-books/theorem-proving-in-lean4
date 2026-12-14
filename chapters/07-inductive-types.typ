#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7. Inductive Types", is-chapter: true)

#metadata(none) <inductive-types>

We have seen that Lean's formal foundation includes basic types, `Prop
`, `Type 0
`, `Type 1
`, `Type 2
`, ..., and allows for the formation of dependent function types, `(x : α) → β
`. In the examples, we have also made use of additional types like `Bool
`, `Nat
`, and `Int
`, and type constructors, like `List
`, and product, `×`. In fact, in Lean's library, every concrete type other than the universes and every type constructor other than dependent arrows is an instance of a general family of type constructions known as _inductive types_. It is remarkable that it is possible to construct a substantial edifice of mathematics based on nothing more than the type universes, dependent arrow types, and inductive types; everything else follows from those.

Intuitively, an inductive type is built up from a specified list of constructors. In Lean, the syntax for specifying such a type is as follows:

```
inductive Foo where
  | constructor₁ : ... → Foo
  | constructor₂ : ... → Foo
  ...
  | constructorₙ : ... → Foo
```

The intuition is that each constructor specifies a way of building new objects of `Foo
`, possibly from previously constructed values. The type `Foo
` consists of nothing more than the objects that are constructed in this way.

We will see below that the arguments of the constructors can include objects of type `Foo
`, subject to a certain “positivity” constraint, which guarantees that elements of `Foo
` are built from the bottom up. Roughly speaking, each `...` can be any arrow type constructed from `Foo
` and previously defined types, in which `Foo
` appears, if at all, only as the “target” of the dependent arrow type.

We will provide a number of examples of inductive types. We will also consider slight generalizations of the scheme above, to mutually defined inductive types, and so-called _inductive families_.

As with the logical connectives, every inductive type comes with introduction rules, which show how to construct an element of the type, and elimination rules, which show how to “use” an element of the type in another construction. The analogy to the logical connectives should not come as a surprise; as we will see below, they, too, are examples of inductive type constructions. You have already seen the introduction rules for an inductive type: they are just the constructors that are specified in the definition of the type. The elimination rules provide for a principle of recursion on the type, which includes, as a special case, a principle of induction as well.

In the next chapter, we will describe Lean's function definition package, which provides even more convenient ways to define functions on inductive types and carry out inductive proofs. But because the notion of an inductive type is so fundamental, we feel it is important to start with a low-level, hands-on understanding. We will start with some basic examples of inductive types, and work our way up to more elaborate and complex examples.
