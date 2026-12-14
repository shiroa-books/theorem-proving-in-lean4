#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10.7. Scoped Instances")

#metadata(none) <scoped-instances>

You can also declare scoped instances in namespaces. This kind of instance is only active when you are inside of the namespace or open the namespace.

```lean
structure Point where
  x : Nat
  y : Nat

namespace Point

scoped instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end Point
-- instance `Add Point` is not active anymore

/--
error: failed to synthesize instance of type class
  HAdd Point Point ?m.3

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (error) in
#check fun (p : Point) => p + p + p
-- fun p => sorry : (p : Point) → ?m.6 p

namespace Point
-- instance `Add Point` is active again
#check fun (p : Point) => p + p + p
-- fun p => p + p + p : Point → Point

end Point

open Point -- activates instance `Add Point`
#check fun (p : Point) => p + p + p
-- fun p => p + p + p : Point → Point
```

You can use the command `open scoped`` <namespace>` to activate scoped attributes but will not “open” the names from the namespace.

```lean
structure Point where
  x : Nat
  y : Nat

namespace Point

scoped instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end Point

open scoped Point -- activates instance `Add Point`
#check fun (p : Point) => p + p + p
-- fun p => p + p + p : Point → Point

/--
error: Unknown identifier `double`
-/
#guard_msgs (error) in
#check fun (p : Point) => double p
-- fun p => sorry : (p : Point) → ?m.2 p
```
