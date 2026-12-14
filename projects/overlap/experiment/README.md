# Comparing two calculations

Open [Compare.html](Compare.html) in a recent browser. Everything needed for the experiment is in that file. It does not send the inputs anywhere. The code in [engine.js](engine.js) is embedded verbatim in the HTML.

## How to read a result

- A direction is the input of an exponential or the answer to a logarithm. The labels A1, A2, B1 and so on refer to those directions, including nested calls in evaluation order.
- Rank counts independent directions over the rational numbers. The tool gives a basis of the shared space with exact coefficients on both sides. For each shared direction w take w and exp(w), and allow arbitrary algebraic operations. This gives the full common field.
- The full field includes all intermediate answers. It already contains all algebraic numbers. The separate final-value comparison is exact for expressions in the input language.
- The mathematical explanation is in [How two calculations overlap](../How-two-calculations-overlap.pdf), especially pages 50–58. It uses the rank and overlap results in [Questions.lean](../Questions.lean) and [Proof.lean](../Proof.lean). The calculator itself was tested outside Lean.

## Grammar

Use one assignment per line and a different name for each. Names begin with a letter and can then use letters, digits and underscores, up to 24 characters total. A name can refer to an earlier assignment on the same side. Comments begin with #. Use ASCII arithmetic operators, positive rational literals inside log and real natural logarithms.

~~~text
u = log(8/3)
v = exp(u/3)
x = exp(v)
y = exp((1+x)^-1)
out = y*x + 0.125
~~~

An exponent written with ^ is a signed integer between −32 and 32. Powers bind more tightly than a unary minus. Nest powers with parentheses. Multiplication and division have the same precedence and associate to the left. The parser accepts exp of an arbitrary expression. For log use a positive integer N or N/D with N, D positive and at most one million. Use ordinary decimal notation, including a leading zero for numbers such as 0.125. The limits on work and intermediate growth stop larger calculations. The code reports an error in that case.

## Recheck the implementation

With Node 20 or later and Python 3.11 or later, run these commands in this directory. Use Python with assertions enabled. The second command includes the first set of tests.

~~~bash
node test.js
python3 crosscheck.py
~~~

The [test cases](test.js) include 23 exact examples and 41 invalid or oversized inputs. The [second check](crosscheck.py) independently predicts vectors in a fixed system of rational coordinates for 196 pairs of calculations. It uses Python fractions and a different order of elimination. It verifies that all displayed local dependencies refer to previously retained directions, each common witness uses rows from the stated side, the common values agree exactly, and the ranks and witness counts are correct. See [results](../checks/examples.txt). The second check tests ranks and witnesses. Equality of final outputs is tested in the JavaScript examples.

The independent coordinate argument uses t = log(2), u = log(3), x = exp(1), y = exp(x), v = exp(1/2), r = √2, s = √3, h = the positive cube root of 2. The recipe theorem gives algebraic independence of t, u, x and y. For the next direction x after 1, use transcendence of x over the earlier prime logs. Replacing x by v preserves independence since v² = x.

The 18 coordinates in the test are rationally independent. First separate the terms with denominators. A pole at t+u = 0 isolates the corresponding term. Poles at y = 0 and y = −1 isolate the reciprocal of y and (x−1)/(y+1). The two terms with denominators x+1 and x+2 are isolated by setting v² to −1 and −2 after clearing denominators. The rest consist of distinct monomials in t, u, v and y together with a constant coefficient in the rational span of 1, r, s, rs, h and h². The prime radical argument in the note separates those six quantities.

This is a finite test with a deterministic seed. The implementation has no formal correctness claim.

