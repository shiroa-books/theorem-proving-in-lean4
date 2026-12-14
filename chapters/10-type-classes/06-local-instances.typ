#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10.6. Local Instances")

#metadata(none) <local-instances>

Type classes are implemented using attributes in Lean. Thus, you can use the `local` modifier to indicate that they only have effect until the current `section` or `namespace` is closed, or until the end of the current file.

```lean
structure Point where
  x : Nat
  y : Nat

section

local instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end -- instance `Add Point` is not active anymore

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.5

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p
```

You can also temporarily disable an instance using the `attribute` command until the current `section` or `namespace` is closed, or until the end of the current file.

```lean
structure Point where
  x : Nat
  y : Nat

instance addPoint : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

attribute [-instance] addPoint

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.5

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p  -- Error: failed to synthesize instance
```

We recommend you only use this command to diagnose problems.
