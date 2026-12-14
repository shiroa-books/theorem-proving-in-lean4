#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.3. More on Sections")

#metadata(none) <more-on-sections>

Lean provides various sectioning mechanisms to help structure a theory. You saw in #cross-link("/chapters/02-dependent-type-theory/06-variables-and-sections.typ")[Variables and Sections] that the `section` command makes it possible not only to group together elements of a theory that go together, but also to declare variables that are inserted as arguments to theorems and definitions, as necessary. Remember that the point of the `variable` command is to declare variables for use in theorems, as in the following example:

```lean
section
variable (x y : Nat)

def double := x + x

#check double y
-- double y : Nat

#check double (2 * x)
-- double (2 * x) : Nat

attribute [local simp] Nat.add_assoc Nat.add_comm Nat.add_left_comm

theorem t1 : double (x + y) = double x + double y := by
  simp [double]

#check t1 y
-- t1 y : ∀ (y_1 : Nat), double (y + y_1) = double y + double y_1

#check t1 (2 * x)
-- t1 (2 * x) : ∀ (y : Nat), double (2 * x + y) = double (2 * x) + double y

theorem t2 : double (x * y) = double x * y := by
  simp [double, Nat.add_mul]

end
```

The definition of `double` does not have to declare `x` as an argument; Lean detects the dependence and inserts it automatically. Similarly, Lean detects the occurrence of `x` in `t1` and `t2`, and inserts it automatically there, too. Note that `double` does _not_ have `y` as argument. Variables are only included in declarations where they are actually used.
