#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "6.2. Importing Files")

#metadata(none) <importing-files>

The goal of Lean's front end is to interpret user input, construct formal expressions, and check that they are well-formed and type-correct. Lean also supports the use of various editors, which provide continuous checking and feedback. More information can be found on the Lean #link("https://lean-lang.org/documentation/")[documentation pages].

The definitions and theorems in Lean's standard library are spread across multiple files. Users may also wish to make use of additional libraries, or develop their own projects across multiple files. When Lean starts, it automatically imports the contents of the library `Init` folder, which includes a number of fundamental definitions and constructions. As a result, most of the examples we present here work “out of the box.”

If you want to use additional files, however, they need to be imported manually, via an `import` statement at the beginning of a file. The command

#quote(block: true)[
`import`` Bar.Baz.Blah`
]

imports the file `Bar/Baz/Blah.olean`, where the descriptions are interpreted relative to the Lean _search path_. Information as to how the search path is determined can be found on the #link("https://lean-lang.org/documentation/")[documentation pages]. By default, it includes the standard library directory, and (in some contexts) the root of the user's local project.

Importing is transitive. In other words, if you import `Foo` and `Foo` imports `Bar`, then you also have access to the contents of `Bar`, and do not need to import it explicitly.
