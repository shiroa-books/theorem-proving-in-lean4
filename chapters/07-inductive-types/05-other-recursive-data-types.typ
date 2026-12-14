#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "7.5. Other Recursive Data Types")

#metadata(none) <other-recursive-data-types>

Let us consider some more examples of inductively defined types. For any type, `α`, the type `List α` of lists of elements of `α` is defined in the library.

```lean
inductive List (α : Type u) where
  | nil  : List α
  | cons (h : α) (t : List α) : List α

namespace List

def append (as bs : List α) : List α :=
  match as with
  | nil       => bs
  | cons a as => cons a (append as bs)

theorem nil_append (as : List α) : append nil as = as :=
  rfl

theorem cons_append (a : α) (as bs : List α) :
    append (cons a as) bs = cons a (append as bs) :=
  rfl

end List
```

A list of elements of type `α` is either the empty list, `nil`, or an element `h : α` followed by a list `t : List α`. The first element, `h`, is commonly known as the “head” of the list, and the remainder, `t`, is known as the “tail.”

As an exercise, prove the following:

```lean
theorem append_nil (as : List α) :
    append as nil = as :=
  sorry

theorem append_assoc (as bs cs : List α) :
    append (append as bs) cs = append as (append bs cs) :=
  sorry
```

Try also defining the function `length : {α : Type u} → List α → Nat` that returns the length of a list, and prove that it behaves as expected (for example, `length (append as bs) = length as + length bs
`).

For another example, we can define the type of binary trees:

```lean
inductive BinaryTree where
  | leaf : BinaryTree
  | node : BinaryTree → BinaryTree → BinaryTree
```

In fact, we can even define the type of countably branching trees:

```lean
inductive CBTree where
  | leaf : CBTree
  | sup : (Nat → CBTree) → CBTree

namespace CBTree

def succ (t : CBTree) : CBTree :=
  sup (fun _ => t)

def toCBTree : Nat → CBTree
  | 0 => leaf
  | n+1 => succ (toCBTree n)

def omega : CBTree :=
  sup toCBTree

end CBTree
```
