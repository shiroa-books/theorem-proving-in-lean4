#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.8. Coercions")

#metadata(none) <coercions>

In Lean, the type of natural numbers, `Nat
`, is different from the type of integers, `Int
`. But there is a function `Int.ofNat
` that embeds the natural numbers in the integers, meaning that we can view any natural number as an integer, when needed. Lean has mechanisms to detect and insert _coercions_ of this sort. Coercions can be explicitly requested using the overloaded `↑` operator.

```lean
variable (m n : Nat)
variable (i j : Int)

#check i + m
-- i + ↑m : Int

#check i + m + j
-- i + ↑m + j : Int

#check i + m + n
-- i + ↑m + ↑n : Int
```
