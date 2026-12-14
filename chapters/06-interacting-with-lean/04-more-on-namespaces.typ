#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.4. More on Namespaces")

#metadata(none) <more-on-namespaces>

In Lean, identifiers are given by hierarchical _names_ like `Foo.Bar.baz`. We saw in #cross-link("/chapters/02-dependent-type-theory/07-namespaces.typ")[Namespaces] that Lean provides mechanisms for working with hierarchical names. The command `namespace`` Foo` causes `Foo` to be prepended to the name of each definition and theorem until `end`` Foo` is encountered. The command `open`` Foo` then creates temporary _aliases_ to definitions and theorems that begin with prefix `Foo`.

```lean
namespace Foo
def bar : Nat := 1
end Foo

open Foo

#check bar
-- Foo.bar : Nat

#check Foo.bar
-- Foo.bar : Nat
```

The following definition

```lean
def Foo.bar : Nat := 1
```

is treated as a macro, and expands to

```lean
namespace Foo
def bar : Nat := 1
end Foo
```

Although the names of theorems and definitions have to be unique, the aliases that identify them do not. When we open a namespace, an identifier may be ambiguous. Lean tries to use type information to disambiguate the meaning in context, but you can always disambiguate by giving the full name. To that end, the string `_root_` is an explicit description of the empty prefix.

```lean
def String.add (a b : String) : String :=
  a ++ b

def Bool.add (a b : Bool) : Bool :=
  a != b

def add (α β : Type) : Type := Sum α β

open Bool
open String

-- This reference is ambiguous:
-- #check add

#check String.add
-- String.add (a b : String) : String

#check Bool.add
-- Bool.add (a b : Bool) : Bool

#check _root_.add
-- _root_.add (α β : Type) : Type

#check add "hello" "world"
-- "hello".add "world" : String

#check add true false
-- true.add false : Bool

#check add Nat Nat
-- _root_.add Nat Nat : Type
```

We can prevent the shorter alias from being created by using the `protected` keyword:

```lean
protected def Foo.bar : Nat := 1

open Foo

/-- error: Unknown identifier `bar` -/
#guard_msgs in
#check bar -- message: error

#check Foo.bar
-- Foo.bar : Nat
```

This is often used for names like `Nat.rec` and `Nat.recOn`, to prevent overloading of common names.

The `open` command admits variations. The command

```lean
open Nat (succ zero gcd)

#check zero
-- Nat.zero : Nat

#eval gcd 15 6
-- 3
```

creates aliases for only the identifiers listed. The command

```lean
open Nat hiding succ gcd

#check zero
-- Nat.zero : Nat

/-- error: Unknown identifier `gcd` -/
#guard_msgs in
#eval gcd 15 6  -- message: error

#eval Nat.gcd 15 6
-- 3
```

creates aliases for everything in the `Nat` namespace _except_ the identifiers listed.

```lean
open Nat renaming mul → times, add → plus

#eval plus (times 2 2) 3
-- 7
```

creates aliases renaming `Nat.mul
` to `times` and `Nat.add
` to `plus`.

It is sometimes useful to `export` aliases from one namespace to another, or to the top level. The command

```lean
export Nat (succ add sub)
```

creates aliases for `succ`, `add`, and `sub` in the current namespace, so that whenever the namespace is open, these aliases are available. If this command is used outside a namespace, the aliases are exported to the top level.
