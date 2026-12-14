#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "8.6. Functional Induction")

#metadata(none) <functional-induction>

Lean generates bespoke induction principles for recursive functions. These induction principles follow the recursive structure of the function's definition, rather than the structure of the datatype. Proofs about functions typically follow the recursive structure of the function itself, so these induction principles allow statements about the function to be proved more conveniently.

For example, using the functional induction principle for `ack` to prove that the result is always greater than `0` requires one case for each arm of the pattern match in `ack`:

```lean
def ack : Nat → Nat → Nat
  | 0,   y   => y+1
  | x+1, 0   => ack x 1
  | x+1, y+1 => ack x (ack (x+1) y)

theorem ack_gt_zero : ack n m > 0 := by
  fun_induction ack with
  | case1 y =>
    simp
  | case2 x ih =>
    exact ih
  | case3 x y ih1 ih2 =>
    simp [ack, *]
```

In `case case1
y : Nat
⊢ y + 1 > 0`, the goal is:

```lean
case case1
y : Nat
⊢ y + 1 > 0
```

The `y + 1` in the goal corresponds to the value returned in the first case of `ack`.

In `case case2
x : Nat
ih : ack x 1 > 0
⊢ ack x 1 > 0`, the goal is:

```lean
case case2
x : Nat
ih : ack x 1 > 0
⊢ ack x 1 > 0
```

The `ack x 1` in the goal corresponds to the value of `ack` applied to the pattern variables `x + 1` and `0` returned in the second case of `ack`. This term is automatically simplified to the right-hand side. Happily, the inductive hypothesis `ih : ack x 1 > 0` corresponds to the recursive call, which is exactly the answer returned in this case.

In `case case3
x : Nat
y : Nat
ih1 : ack (x + 1) y > 0
ih2 : ack x (ack (x + 1) y) > 0
⊢ ack x (ack (x + 1) y) > 0`, the goal is:

```lean
case case3
x : Nat
y : Nat
ih1 : ack (x + 1) y > 0
ih2 : ack x (ack (x + 1) y) > 0
⊢ ack x (ack (x + 1) y) > 0
```

The `ack x (ack (x + 1) y)` in the goal corresponds to the value returned in the third case of `ack`, when `ack` applied to `x + 1` and `y + 1` has been reduced. The inductive hypotheses `ih1 : ack (x + 1) y > 0` and `ih2 : ack x (ack (x + 1) y) > 0` correspond to the recursive calls, with `ih1` matching the nested recursive call. Once again, the induction hypothesis is suitable.

Using `fun_induction ack` results in goals and induction hypotheses that match the recursive structure of `ack`. As a result, the proof can be a single line:

```lean
theorem ack_gt_zero : ack n m > 0 := by
  fun_induction ack <;> simp [*, ack]
```

There is also a `fun_cases` tactic which is analogous to the `cases` tactic. It generates a case for each branch in a function's control flow. Both it and `fun_induction` additionally provide assumptions that rule out the paths that were not taken.

This function `f` represents a five-way Boolean disjunction:

```lean
def f : Bool → Bool → Bool → Bool → Bool → Bool
  | true, _, _, _ , _ => true
  | _, true, _, _ , _ => true
  | _, _, true, _ , _ => true
  | _, _, _, true, _  => true
  | _, _, _, _, x  => x
```

To prove that it is disjunction, the last case requires knowledge that none of the arguments are `true`. This knowledge is provided by the tactic:

```lean
theorem f_or : f b1 b2 b3 b4 b5 = (b1 || b2 || b3 || b4 || b5) := by
  fun_cases f
  all_goals sorry
```

Each case includes an assumption that rules out the prior cases:

```lean
case case1
b2 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
⊢ true = (true || b2 || b3 || b4 || b5)

case case2
b1 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
x✝ : b1 = true → False
⊢ true = (b1 || true || b3 || b4 || b5)

case case3
b1 : Bool
b2 : Bool
b4 : Bool
b5 : Bool
x✝¹ : b1 = true → False
x✝ : b2 = true → False
⊢ true = (b1 || b2 || true || b4 || b5)

case case4
b1 : Bool
b2 : Bool
b3 : Bool
b5 : Bool
x✝² : b1 = true → False
x✝¹ : b2 = true → False
x✝ : b3 = true → False
⊢ true = (b1 || b2 || b3 || true || b5)

case case5
b1 : Bool
b2 : Bool
b3 : Bool
b4 : Bool
b5 : Bool
x✝³ : b1 = true → False
x✝² : b2 = true → False
x✝¹ : b3 = true → False
x✝ : b4 = true → False
⊢ b5 = (b1 || b2 || b3 || b4 || b5)
```

The `simp_all` tactic, which simplifies all the assumptions and the goal together, can dispatch all cases:

```lean
theorem f_or : f b1 b2 b3 b4 b5 = (b1 || b2 || b3 || b4 || b5) := by
  fun_cases f <;> simp_all
```
