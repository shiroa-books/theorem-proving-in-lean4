#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.3. Function Abstraction and Evaluation")

#metadata(none) <function-abstraction-and-evaluation>

Lean provides a `fun` (or `λ`) keyword to create a function from an expression as follows:

```lean
#check fun (x : Nat) => x + 5
-- fun x => x + 5 : Nat → Nat
-- λ and fun mean the same thing
#check λ (x : Nat) => x + 5
-- fun x => x + 5 : Nat → Nat
```

The type `Nat
` can be inferred in this example:

```lean
#check fun x => x + 5
-- fun x => x + 5 : Nat → Nat
#check λ x => x + 5
-- fun x => x + 5 : Nat → Nat
```

You can evaluate a lambda function by passing the required parameters:

```lean
#eval (λ x : Nat => x + 5) 10
-- 15
```

Creating a function from another expression is a process known as _lambda abstraction_. Suppose you have the variable `x : α` and you can construct an expression `t : β`, then the expression `fun (x : α) => t
`, or, equivalently, `λ (x : α) => t
`, is an object of type `α → β
`. Think of this as the function from `α
` to `β
` which maps any value `x` to the value `t`.

Here are some more examples

```lean
#check fun x : Nat => fun y : Bool => if not y then x + 1 else x + 2
-- fun x y => if (!y) = true then x + 1 else x + 2 : Nat → Bool → Nat
#check fun (x : Nat) (y : Bool) => if not y then x + 1 else x + 2
-- fun x y => if (!y) = true then x + 1 else x + 2 : Nat → Bool → Nat
#check fun x y => if not y then x + 1 else x + 2
-- fun x y => if (!y) = true then x + 1 else x + 2 : Nat → Bool → Nat
```

Lean interprets the final three examples as the same expression; in the last expression, Lean infers the type of `x` and `y` from the expression `if not y then x + 1 else x + 2`.

Some mathematically common examples of operations of functions can be described in terms of lambda abstraction:

```lean
def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check fun x : Nat => x
-- fun x => x : Nat → Nat
#check fun x : Nat => true
-- fun x => true : Nat → Bool
#check fun x : Nat => g (f x)
-- fun x => g (f x) : Nat → Bool
#check fun x => g (f x)
-- fun x => g (f x) : Nat → Bool
```

Think about what these expressions mean. The expression `fun x : Nat => x
` denotes the identity function on `Nat
`, the expression `fun x : Nat => true
` denotes the constant function that always returns `true
`, and `fun x : Nat => g (f x)` denotes the composition of `f` and `g`.  You can, in general, leave off the type annotation and let Lean infer it for you.  So, for example, you can write `fun x => g (f x)` instead of `fun x : Nat => g (f x)`.

You can pass functions as parameters and by giving them names `f` and `g` you can then use those functions in the implementation:

```lean
#check fun (g : String → Bool) (f : Nat → String) (x : Nat) => g (f x)
-- fun g f x => g (f x) : (String → Bool) → (Nat → String) → Nat → Bool
```

You can also pass types as parameters:

```lean
#check fun (α β γ : Type) (g : β → γ) (f : α → β) (x : α) => g (f x)
-- fun α β γ g f x => g (f x) : (α β γ : Type) → (β → γ) → (α → β) → α → γ
```

The last expression, for example, denotes the function that takes three types, `α`, `β`, and `γ`, and two functions, `g : β → γ` and `f : α → β`, and returns the composition of `g` and `f`. (Making sense of the type of this function requires an understanding of _dependent products_, which will be explained below.)

The general form of a lambda expression is `fun (x : α) => t
`, where the variable `x` is a “bound variable”: it is really a placeholder, whose “scope” does not extend beyond the expression `t`.  For example, the variable `b` in the expression `fun (b : β) (x : α) => b
` has nothing to do with the constant `b
` declared earlier.  In fact, the expression denotes the same function as `fun (u : β) (z : α) => u
`.

Formally, expressions that are the same up to a renaming of bound variables are called _alpha equivalent_, and are considered “the same.” Lean recognizes this equivalence.

Notice that applying a term `t : α → β` to a term `s : α` yields an expression `t s : β
`. Returning to the previous example and renaming bound variables for clarity, notice the types of the following expressions:

```lean
#check (fun x : Nat => x) 1
-- (fun x => x) 1 : Nat
#check (fun x : Nat => true) 1
-- (fun x => true) 1 : Bool

def f (n : Nat) : String := toString n
def g (s : String) : Bool := s.length > 0

#check
  (fun (α β γ : Type) (u : β → γ) (v : α → β) (x : α) => u (v x)) Nat String Bool g f 0
-- (fun α β γ u v x => u (v x)) Nat String Bool g f 0 : Bool
```

As expected, the expression `(fun x : Nat =>  x) 1
` has type `Nat
`. In fact, more should be true: applying the expression `(fun x : Nat => x)
` to `1
` should “return” the value `1
`. And, indeed, it does:

```lean
#eval (fun x : Nat => x) 1
-- 1
#eval (fun x : Nat => true) 1
-- true
```

You will see later how these terms are evaluated. For now, notice that this is an important feature of dependent type theory: every term has a computational behavior, and supports a notion of _normalization_. In principle, two terms that reduce to the same value are called _definitionally equal_. They are considered “the same” by Lean's type checker, and Lean does its best to recognize and support these identifications.

Lean is a complete programming language. It has a compiler that generates a binary executable and an interactive interpreter. You can use the command `#eval` to execute expressions, and it is the preferred way of testing your functions.
