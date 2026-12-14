#import "@preview/shiroa:0.4.0": *

#show: book

#book-meta(
  title: "Theorem Proving in Lean 4",
  authors: ("Jeremy Avigad", "Leonardo de Moura", "Soonho Kong", "Sebastian Ullrich"),
  repository: "https://github.com/leanprover/theorem_proving_in_lean4",
  summary: [
    - #prefix-chapter("chapters/00-preface.typ")[Preface]
    = 1. Introduction
    - #chapter("chapters/01-intro.typ")[1. Introduction]
    - #chapter("chapters/01-intro/01-computers-and-theorem-proving.typ")[1.1. Computers and Theorem Proving]
    - #chapter("chapters/01-intro/02-about-lean.typ")[1.2. About Lean]
    - #chapter("chapters/01-intro/03-about-this-book.typ")[1.3. About this Book]
    - #chapter("chapters/01-intro/04-acknowledgments.typ")[1.4. Acknowledgments]
    = 2. Dependent Type Theory
    - #chapter("chapters/02-dependent-type-theory.typ")[2. Dependent Type Theory]
    - #chapter("chapters/02-dependent-type-theory/01-simple-type-theory.typ")[2.1. Simple Type Theory]
    - #chapter("chapters/02-dependent-type-theory/02-types-as-objects.typ")[2.2. Types as objects]
    - #chapter("chapters/02-dependent-type-theory/03-function-abstraction-and-evaluation.typ")[2.3. Function Abstraction and Evaluation]
    - #chapter("chapters/02-dependent-type-theory/04-definitions.typ")[2.4. Definitions]
    - #chapter("chapters/02-dependent-type-theory/05-local-definitions.typ")[2.5. Local Definitions]
    - #chapter("chapters/02-dependent-type-theory/06-variables-and-sections.typ")[2.6. Variables and Sections]
    - #chapter("chapters/02-dependent-type-theory/07-namespaces.typ")[2.7. Namespaces]
    - #chapter("chapters/02-dependent-type-theory/08-what-makes-dependent-type-theory-dependent.typ")[2.8. What makes dependent type theory dependent?]
    - #chapter("chapters/02-dependent-type-theory/09-implicit-arguments.typ")[2.9. Implicit Arguments]
    = 3. Propositions and Proofs
    - #chapter("chapters/03-propositions-and-proofs.typ")[3. Propositions and Proofs]
    - #chapter("chapters/03-propositions-and-proofs/01-propositions-as-types.typ")[3.1. Propositions as Types]
    - #chapter("chapters/03-propositions-and-proofs/02-working-with-propositions-as-types.typ")[3.2. Working with Propositions as Types]
    - #chapter("chapters/03-propositions-and-proofs/03-propositional-logic.typ")[3.3. Propositional Logic]
    - #chapter("chapters/03-propositions-and-proofs/04-introducing-auxiliary-subgoals.typ")[3.4. Introducing Auxiliary Subgoals]
    - #chapter("chapters/03-propositions-and-proofs/05-classical-logic.typ")[3.5. Classical Logic]
    - #chapter("chapters/03-propositions-and-proofs/06-examples-of-propositional-validities.typ")[3.6. Examples of Propositional Validities]
    - #chapter("chapters/03-propositions-and-proofs/07-exercises.typ")[3.7. Exercises]
    = 4. Quantifiers and Equality
    - #chapter("chapters/04-quantifiers-and-equality.typ")[4. Quantifiers and Equality]
    - #chapter("chapters/04-quantifiers-and-equality/01-the-universal-quantifier.typ")[4.1. The Universal Quantifier]
    - #chapter("chapters/04-quantifiers-and-equality/02-equality.typ")[4.2. Equality]
    - #chapter("chapters/04-quantifiers-and-equality/03-calculational-proofs.typ")[4.3. Calculational Proofs]
    - #chapter("chapters/04-quantifiers-and-equality/04-the-existential-quantifier.typ")[4.4. The Existential Quantifier]
    - #chapter("chapters/04-quantifiers-and-equality/05-more-on-the-proof-language.typ")[4.5. More on the Proof Language]
    - #chapter("chapters/04-quantifiers-and-equality/06-exercises.typ")[4.6. Exercises]
    = 5. Tactics
    - #chapter("chapters/05-tactics.typ")[5. Tactics]
    - #chapter("chapters/05-tactics/01-entering-tactic-mode.typ")[5.1. Entering Tactic Mode]
    - #chapter("chapters/05-tactics/02-basic-tactics.typ")[5.2. Basic Tactics]
    - #chapter("chapters/05-tactics/03-more-tactics.typ")[5.3. More Tactics]
    - #chapter("chapters/05-tactics/04-structuring-tactic-proofs.typ")[5.4. Structuring Tactic Proofs]
    - #chapter("chapters/05-tactics/05-tactic-combinators.typ")[5.5. Tactic Combinators]
    - #chapter("chapters/05-tactics/06-rewriting.typ")[5.6. Rewriting]
    - #chapter("chapters/05-tactics/07-using-the-simplifier.typ")[5.7. Using the Simplifier]
    - #chapter("chapters/05-tactics/08-split-tactic.typ")[5.8. Split Tactic]
    - #chapter("chapters/05-tactics/09-extensible-tactics.typ")[5.9. Extensible Tactics]
    - #chapter("chapters/05-tactics/10-exercises.typ")[5.10. Exercises]
    = 6. Interacting with Lean
    - #chapter("chapters/06-interacting-with-lean.typ")[6. Interacting with Lean]
    - #chapter("chapters/06-interacting-with-lean/01-messages.typ")[6.1. Messages]
    - #chapter("chapters/06-interacting-with-lean/02-importing-files.typ")[6.2. Importing Files]
    - #chapter("chapters/06-interacting-with-lean/03-more-on-sections.typ")[6.3. More on Sections]
    - #chapter("chapters/06-interacting-with-lean/04-more-on-namespaces.typ")[6.4. More on Namespaces]
    - #chapter("chapters/06-interacting-with-lean/05-attributes.typ")[6.5. Attributes]
    - #chapter("chapters/06-interacting-with-lean/06-more-on-implicit-arguments.typ")[6.6. More on Implicit Arguments]
    - #chapter("chapters/06-interacting-with-lean/07-notation.typ")[6.7. Notation]
    - #chapter("chapters/06-interacting-with-lean/08-coercions.typ")[6.8. Coercions]
    - #chapter("chapters/06-interacting-with-lean/09-displaying-information.typ")[6.9. Displaying Information]
    - #chapter("chapters/06-interacting-with-lean/10-setting-options.typ")[6.10. Setting Options]
    - #chapter("chapters/06-interacting-with-lean/11-using-the-library.typ")[6.11. Using the Library]
    - #chapter("chapters/06-interacting-with-lean/12-auto-bound-implicit-arguments.typ")[6.12. Auto Bound Implicit Arguments]
    - #chapter("chapters/06-interacting-with-lean/13-implicit-lambdas.typ")[6.13. Implicit Lambdas]
    - #chapter("chapters/06-interacting-with-lean/14-sugar-for-simple-functions.typ")[6.14. Sugar for Simple Functions]
    - #chapter("chapters/06-interacting-with-lean/15-named-arguments.typ")[6.15. Named Arguments]
    = 7. Inductive Types
    - #chapter("chapters/07-inductive-types.typ")[7. Inductive Types]
    - #chapter("chapters/07-inductive-types/01-enumerated-types.typ")[7.1. Enumerated Types]
    - #chapter("chapters/07-inductive-types/02-constructors-with-arguments.typ")[7.2. Constructors with Arguments]
    - #chapter("chapters/07-inductive-types/03-inductively-defined-propositions.typ")[7.3. Inductively Defined Propositions]
    - #chapter("chapters/07-inductive-types/04-defining-the-natural-numbers.typ")[7.4. Defining the Natural Numbers]
    - #chapter("chapters/07-inductive-types/05-other-recursive-data-types.typ")[7.5. Other Recursive Data Types]
    - #chapter("chapters/07-inductive-types/06-tactics-for-inductive-types.typ")[7.6. Tactics for Inductive Types]
    - #chapter("chapters/07-inductive-types/07-inductive-families.typ")[7.7. Inductive Families]
    - #chapter("chapters/07-inductive-types/08-axiomatic-details.typ")[7.8. Axiomatic Details]
    - #chapter("chapters/07-inductive-types/09-mutual-and-nested-inductive-types.typ")[7.9. Mutual and Nested Inductive Types]
    - #chapter("chapters/07-inductive-types/10-exercises.typ")[7.10. Exercises]
    = 8. Induction and Recursion
    - #chapter("chapters/08-induction-and-recursion.typ")[8. Induction and Recursion]
    - #chapter("chapters/08-induction-and-recursion/01-pattern-matching.typ")[8.1. Pattern Matching]
    - #chapter("chapters/08-induction-and-recursion/02-wildcards-and-overlapping-patterns.typ")[8.2. Wildcards and Overlapping Patterns]
    - #chapter("chapters/08-induction-and-recursion/03-structural-recursion-and-induction.typ")[8.3. Structural Recursion and Induction]
    - #chapter("chapters/08-induction-and-recursion/04-local-recursive-declarations.typ")[8.4. Local recursive declarations]
    - #chapter("chapters/08-induction-and-recursion/05-well-founded-recursion-and-induction.typ")[8.5. Well-Founded Recursion and Induction]
    - #chapter("chapters/08-induction-and-recursion/06-functional-induction.typ")[8.6. Functional Induction]
    - #chapter("chapters/08-induction-and-recursion/07-mutual-recursion.typ")[8.7. Mutual Recursion]
    - #chapter("chapters/08-induction-and-recursion/08-dependent-pattern-matching.typ")[8.8. Dependent Pattern Matching]
    - #chapter("chapters/08-induction-and-recursion/09-inaccessible-patterns.typ")[8.9. Inaccessible Patterns]
    - #chapter("chapters/08-induction-and-recursion/10-match-expressions.typ")[8.10. Match Expressions]
    - #chapter("chapters/08-induction-and-recursion/11-exercises.typ")[8.11. Exercises]
    = 9. Structures and Records
    - #chapter("chapters/09-structures-and-records.typ")[9. Structures and Records]
    - #chapter("chapters/09-structures-and-records/01-declaring-structures.typ")[9.1. Declaring Structures]
    - #chapter("chapters/09-structures-and-records/02-objects.typ")[9.2. Objects]
    - #chapter("chapters/09-structures-and-records/03-inheritance.typ")[9.3. Inheritance]
    = 10. Type Classes
    - #chapter("chapters/10-type-classes.typ")[10. Type Classes]
    - #chapter("chapters/10-type-classes/01-chaining-instances.typ")[10.1. Chaining Instances]
    - #chapter("chapters/10-type-classes/02-tostring.typ")[10.2. ToString]
    - #chapter("chapters/10-type-classes/03-numerals.typ")[10.3. Numerals]
    - #chapter("chapters/10-type-classes/04-output-parameters.typ")[10.4. Output Parameters]
    - #chapter("chapters/10-type-classes/05-default-instances.typ")[10.5. Default Instances]
    - #chapter("chapters/10-type-classes/06-local-instances.typ")[10.6. Local Instances]
    - #chapter("chapters/10-type-classes/07-scoped-instances.typ")[10.7. Scoped Instances]
    - #chapter("chapters/10-type-classes/08-decidable-propositions.typ")[10.8. Decidable Propositions]
    - #chapter("chapters/10-type-classes/09-managing-type-class-inference.typ")[10.9. Managing Type Class Inference]
    - #chapter("chapters/10-type-classes/10-coercions-using-type-classes.typ")[10.10. Coercions using Type Classes]
    = 11. The Conversion Tactic Mode
    - #chapter("chapters/11-conv.typ")[11. The Conversion Tactic Mode]
    - #chapter("chapters/11-conv/01-basic-navigation-and-rewriting.typ")[11.1. Basic navigation and rewriting]
    - #chapter("chapters/11-conv/02-pattern-matching-conv.typ")[11.2. Pattern matching]
    - #chapter("chapters/11-conv/03-structuring-conversion-tactics.typ")[11.3. Structuring conversion tactics]
    - #chapter("chapters/11-conv/04-other-tactics-inside-conversion-mode.typ")[11.4. Other tactics inside conversion mode]
    = 12. Axioms and Computation
    - #chapter("chapters/12-axioms-and-computation.typ")[12. Axioms and Computation]
    - #chapter("chapters/12-axioms-and-computation/01-historical-and-philosophical-context.typ")[12.1. Historical and Philosophical Context]
    - #chapter("chapters/12-axioms-and-computation/02-propositional-extensionality.typ")[12.2. Propositional Extensionality]
    - #chapter("chapters/12-axioms-and-computation/03-function-extensionality.typ")[12.3. Function Extensionality]
    - #chapter("chapters/12-axioms-and-computation/04-quotients.typ")[12.4. Quotients]
    - #chapter("chapters/12-axioms-and-computation/05-choice.typ")[12.5. Choice]
    - #chapter("chapters/12-axioms-and-computation/06-the-law-of-the-excluded-middle.typ")[12.6. The Law of the Excluded Middle]
  ],
)

// re-export page template and helpers
#import "/templates/page.typ": project
#import "/templates/helpers.typ": lean-output, example-file, callout
#let book-page = project
#let cross-link = cross-link
