#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.7. Namespaces")

#metadata(none) <namespaces>

Lean provides you with the ability to group definitions into nested, hierarchical _namespaces_:

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
  def ffa : Nat := f (f a)

  #check a
-- Foo.a : Nat
  #check f
-- Foo.f (x : Nat) : Nat
  #check fa
-- Foo.fa : Nat
  #check ffa
-- Foo.ffa : Nat
  #check Foo.fa
-- Foo.fa : Nat
end Foo

-- #check a  -- error
-- #check f  -- error
#check Foo.a
-- Foo.a : Nat
#check Foo.f
-- Foo.f (x : Nat) : Nat
#check Foo.fa
-- Foo.fa : Nat
#check Foo.ffa
-- Foo.ffa : Nat

open Foo

#check a
-- Foo.a : Nat
#check f
-- Foo.f (x : Nat) : Nat
#check fa
-- Foo.fa : Nat
#check Foo.fa
-- Foo.fa : Nat
```

When you declare that you are working in the namespace `Foo`, every identifier you declare has a full name with prefix “`Foo.`”. Within the namespace, you can refer to identifiers by their shorter names, but once you end the namespace, you have to use the longer names. Unlike `section`, namespaces require a name. There is only one anonymous namespace at the root level.

The `open` command brings the shorter names into the current context. Often, when you import a module, you will want to open one or more of the namespaces it contains, to have access to the short identifiers. But sometimes you will want to leave this information protected by a fully qualified name, for example, when they conflict with identifiers in another namespace you want to use. Thus namespaces give you a way to manage names in your working environment.

For example, Lean groups definitions and theorems involving lists into a namespace `List`.

```lean
#check List.nil
-- List.nil.{u} {α : Type u} : List α
#check List.cons
-- List.cons.{u} {α : Type u} (head : α) (tail : List α) : List α
#check List.map
-- List.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (l : List α) : List β
```

The command `open List` allows you to use the shorter names:

```lean
open List

#check nil
-- List.nil.{u} {α : Type u} : List α
#check cons
-- List.cons.{u} {α : Type u} (head : α) (tail : List α) : List α
#check map
-- List.map.{u_1, u_2} {α : Type u_1} {β : Type u_2} (f : α → β) (l : List α) : List β
```

Like sections, namespaces can be nested:

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a

  namespace Bar
    def ffa : Nat := f (f a)

    #check fa
-- Foo.fa : Nat
    #check ffa
-- Foo.Bar.ffa : Nat
  end Bar

  #check fa
-- Foo.fa : Nat
  #check Bar.ffa
-- Foo.Bar.ffa : Nat
end Foo

#check Foo.fa
-- Foo.fa : Nat
#check Foo.Bar.ffa
-- Foo.Bar.ffa : Nat

open Foo

#check fa
-- Foo.fa : Nat
#check Bar.ffa
-- Foo.Bar.ffa : Nat
```

Namespaces that have been closed can later be reopened, even in another file:

```lean
namespace Foo
  def a : Nat := 5
  def f (x : Nat) : Nat := x + 7

  def fa : Nat := f a
end Foo

#check Foo.a
-- Foo.a : Nat
#check Foo.f
-- Foo.f (x : Nat) : Nat

namespace Foo
  def ffa : Nat := f (f a)
end Foo
```

Like sections, nested namespaces have to be closed in the order they are opened. Namespaces and sections serve different purposes: namespaces organize data and sections declare variables for insertion in definitions. Sections are also useful for delimiting the scope of commands such as `set_option` and `open`.

In many respects, however, a `namespace`` ... ``end` block behaves the same as a `section`` ... ``end` block. In particular, if you use the `variable` command within a namespace, its scope is limited to the namespace. Similarly, if you use an `open` command within a namespace, its effects disappear when the namespace is closed.
