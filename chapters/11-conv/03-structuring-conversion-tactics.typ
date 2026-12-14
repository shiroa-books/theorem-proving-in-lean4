#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "11.3. Structuring conversion tactics")

#metadata(none) <structuring-conversion-tactics>

Curly brackets and `.` can also be used in `conv` mode to structure tactics:

```lean
example (a b c : Nat) : (0 + a) * (b * c) = a * (c * b) := by
  conv =>
    lhs
    congr
    . rw [Nat.zero_add]
    . rw [Nat.mul_comm]
```
