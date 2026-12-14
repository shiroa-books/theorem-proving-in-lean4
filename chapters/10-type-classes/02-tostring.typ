#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "10.2. ToString")

#metadata(none) <tostring>

The polymorphic method `toString` has type `{α : Type u} → [ToString α] → α → String
`. You implement the instance for your own types and use chaining to convert complex values into strings. Lean comes with `ToString
` instances for most builtin types.

```lean
structure Person where
  name : String
  age  : Nat

instance : ToString Person where
  toString p := p.name ++ "@" ++ toString p.age

#eval toString { name := "Leo", age := 542 : Person }
-- "Leo@542"

#eval toString ({ name := "Daniel", age := 18 : Person }, "hello")
-- "(Daniel@18, hello)"
```
