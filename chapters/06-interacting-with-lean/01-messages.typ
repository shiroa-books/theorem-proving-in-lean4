#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.1. Messages")

#metadata(none) <messages>

Lean produces three kinds of messages:

/ Errors: Errors are produced when an inconsistency in the code means that it can't be processed. Examples include syntax errors (e.g. a missing `)`) and type errors such as attempting to add a natural number to a function.
/ Warnings: Warnings describe potential problems with the code, such as the presence of `sorry
  `. Unlike with errors, the code is not meaningless; however, warnings deserve careful attention.
/ Information: Information doesn't indicate any problem with the code, and includes output from commands such as `#check` and `#eval`.

Lean can check that a command produces the expected messages. If the messages match, then any errors are disregarded; this can be used to ensure that the right errors occur. If they don't, an error is produced. You can use the `#guard_msgs` command to indicate which messages are expected.

Here is an example:

```lean
/--
error: Type mismatch
  "Not a number"
has type
  String
but is expected to have type
  Nat
-/
#guard_msgs in
def x : Nat := "Not a number"
```

Including a message category in parentheses after `#guard_msgs` causes it to check only the specified category, letting others through. In this example, `#eval` issues an error due to the presence of `sorry
`, but the warning that is always issued for `sorry
` is displayed as usual:

```lean
/--
error: Aborting evaluation since the expression depends on the
'sorry' axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!'
command.
-/
#guard_msgs(error) in
#eval (sorry : Nat)
-- warning: declaration uses `sorry`
```

Without the configuration, both messages are captured:

```lean
/--
error: Aborting evaluation since the expression depends on the 'sorry'
axiom, which can lead to runtime instability and crashes.

To attempt to evaluate anyway despite the risks, use the '#eval!'
command.
---
warning: declaration uses `sorry`
-/
#guard_msgs in
#eval (sorry : Nat)
```

Some examples in this book use `#guard_msgs` to indicate expected errors.
