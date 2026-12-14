#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7.10. Exercises")

+ Try defining other operations on the natural numbers, such as multiplication, the predecessor function (with `pred 0 = 0
  `), truncated subtraction (with `n - m = 0
  ` when `m
  ` is greater than or equal to `n
  `), and exponentiation. Then try proving some of their basic properties, building on the theorems we have already proved.

  Since many of these are already defined in Lean's core library, you should work within a namespace named `Hidden`, or something like that, in order to avoid name clashes.
+ Define some operations on lists, like a `length
  ` function or the `reverse
  ` function. Prove some properties, such as the following:

  a. `length (xs ++ ys) = length xs + length ys
  `

  b. `length (reverse xs) = length xs
  `

  c. `reverse (reverse xs) = xs
  `
+ Define an inductive data type consisting of terms built up from the following constructors:

  - `const n
    `, a constant denoting the natural number `n
    `
  - `var n
    `, a variable, numbered `n
    `
  - `plus s t
    `, denoting the sum of `s` and `t`
  - `times s t
    `, denoting the product of `s` and `t`

  Recursively define a function that evaluates any such term with respect to an assignment of values to the variables.
+ Similarly, define the type of propositional formulas, as well as functions on the type of such formulas: an evaluation function, functions that measure the complexity of a formula, and a function that substitutes another formula for a given variable.
