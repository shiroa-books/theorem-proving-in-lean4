#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "2.4. Definitions")

#metadata(none) <definitions>

Recall that the `def` keyword provides one important way of declaring new named objects.

```lean
def double (x : Nat) : Nat :=
  x + x
```

This might look more familiar to you if you know how functions work in other programming languages. The name `double` is defined as a function that takes an input parameter `x` of type `Nat
`, where the result of the call is `x + x`, so it is returning type `Nat
`. You can then invoke this function using:

```lean
#eval double 3
-- 6
```

In this case you can think of `def` as a kind of named `fun`. The following yields the same result:

```lean
def double : Nat → Nat :=
  fun x => x + x

#eval double 3
-- 6
```

You can omit the type declarations when Lean has enough information to infer it.  Type inference is an important part of Lean:

```lean
def double :=
  fun (x : Nat) => x + x
```

The general form of a definition is `def foo : α := bar` where `α` is the type returned from the expression `bar`.  Lean can usually infer the type `α`, but it is often a good idea to write it explicitly.  This clarifies your intention, and Lean will flag an error if the right-hand side of the definition does not have a matching type.

The right hand side `bar` can be any expression, not just a lambda. So `def` can also be used to simply name a value like this:

```lean
def pi := 3.141592654
```

`def` can take multiple input parameters.  Let's create one that adds two natural numbers:

```lean
def add (x y : Nat) :=
  x + y

#eval add 3 2
-- 5
```

The parameter list can be separated like this:

```lean
def add (x : Nat) (y : Nat) :=
  x + y

#eval add (double 3) (7 + 9)
-- 22
```

Notice here we called the `double` function to create the first parameter to `add`.

You can use other more interesting expressions inside a `def`:

```lean
def greater (x y : Nat) :=
  if x > y then x
  else y
```

You can probably guess what this one will do.

You can also define a function that takes another function as input. The following calls a given function twice passing the output of the first invocation to the second:

```lean
def doTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

#eval doTwice double 2
-- 8
```

Now to get a bit more abstract, you can also specify arguments that are like type parameters:

```lean
def compose (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ :=
  g (f x)
```

This means `compose` is a function that takes any two functions as input arguments, so long as those functions each take only one input. The type algebra `β → γ` and `α → β` means it is a requirement that the type of the output of the second function must match the type of the input to the first function—which makes sense, otherwise the two functions would not be composable.

`compose` also takes a 3rd argument of type `α` which it uses to invoke the second function (locally named `f`) and it passes the result of that function (which is type `β`) as input to the first function (locally named `g`).  The first function returns a type `γ` so that is also the return type of the `compose` function.

`compose` is also very general in that it works over any type `α β γ`.  This means `compose` can compose just about any 2 functions so long as they each take one parameter, and so long as the type of output of the second matches the input of the first.  For example:

```lean
def square (x : Nat) : Nat :=
  x * x

#eval compose Nat Nat Nat double square 3
-- 18
```

While Lean fundamentally considers a defined name to be the same as its unfolding, not all names are unfolded in all contexts. Take this example that defines `Natural` as an alternative name for `Nat`:

```lean
def Natural := Nat
```

```lean
def five : Natural := 5
/-
error: failed to synthesize instance of type class
  OfNat Natural 5
numerals are polymorphic in Lean, but the numeral `5` cannot be used in a context where the expected type is
  Natural
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
```

When a name is defined using `def`, it is called _semireducible_: Lean will unfold it when absolutely necessary to establish that two terms are definitionally equal, but most automated features will leave references to the defined name untouched.
