#import "/book.typ": book-page, cross-link, lean-output, example-file, callout
#show: book-page.with(title: "11. The Conversion Tactic Mode", is-chapter: true)

#metadata(none) <conv>

Inside a tactic block, one can use the keyword `conv` to enter _conversion mode_. This mode allows to travel inside assumptions and goals, even inside function abstractions and dependent arrows, to apply rewriting or simplifying steps.
