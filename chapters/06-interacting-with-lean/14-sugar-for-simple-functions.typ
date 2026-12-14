#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.14. Sugar for Simple Functions")

#metadata(none) <sugar-for-simple-functions>

Lean includes a notation for describing simple functions using anonymous placeholders rather than `fun`. When `·` occurs as part of a term, the nearest enclosing parentheses become a function with the `·` as its argument. If the parentheses include multiple placeholders without other intervening parentheses, then they are made into arguments from left to right. Here are a few examples:

```lean
#check (· + 1)
-- fun x => x + 1 : Nat → Nat

#check (2 - ·)
-- fun x => 2 - x : Nat → Nat

#eval [1, 2, 3, 4, 5].foldl (· * ·) 1
-- 120

def f (x y z : Nat) :=
  x + y + z

#check (f · 1 ·)
-- fun x1 x2 => f x1 1 x2 : Nat → Nat → Nat

#eval [(1, 2), (3, 4), (5, 6)].map (·.1)
-- [1, 3, 5]
```

Nested parentheses introduce new functions. In the following example, two different lambda expressions are created:

```lean
#check (Prod.mk · (· + 1))
-- fun x => (x, fun x => x + 1) : ?m.1 → ?m.1 × (Nat → Nat)
```
