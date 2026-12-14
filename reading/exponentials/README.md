# Four families of exponential equations

[Home](../../README.md) · [37 exact implications](../../projects/exponential-relations/Clients.lean) · [Proof and verification](../../projects/exponential-relations/README.md)

A pair of equations can look like two constraints while giving only one. For example, multiply all of $e^x+e^y=1$ by $e^t$ and you get $e^{x+t}+e^{y+t}=e^t$. Both equations say the same thing. How do we recognize disguised copies?

A **derivation** is a way to assign rates of change to numbers. It respects addition and the product rule. Consequently it respects all polynomial identities. If two numbers can be assigned arbitrary rates independently while a chosen field of coefficients stays fixed, the two satisfy no polynomial equation over that field other than the zero equation. To see the obstruction, differentiate a hypothetical nonzero relation of lowest total degree. One rate at a time forces each partial derivative to vanish there. At least one derivative is a nonzero polynomial of lower degree, a contradiction in characteristic zero.

Ordinary calculus has $d(e^z)=e^z d(z)$. A field derivation needs only the algebraic rules. [OpenAI’s discrepancy theorem](../../CREDITS.md#exponentials-and-logarithms) lets us prescribe the difference $d(z)-d(e^z)/e^z$ as an additive function of $z$. The proof in each note identifies which rates are actually available when many exponential equations interact.

## Pick an example

| Note | Question | Lean source |
| --- | --- | --- |
| [Exponential cycles](cycles/Exponential-cycles.pdf) | The equations $e^x=y^2+2$ and $e^y=x^2+3$ determine a unique real pair. Can $x$ and $y$ still be algebraically independent? Yes. | [Real pair](../../projects/exponential-relations/MathLab/CycleExample.lean) and [seven applications](../../projects/exponential-relations/Clients.lean#L18-L50) |
| [A tree of logarithms](fields/A-tree-of-logarithms.pdf) | Starting at the positive solution of $e^r=r+2$, apply $x\mapsto\log(x+2n+1)$ for any nonnegative integer $n$. What relations remain among all the different paths? | [Nine applications](../../projects/exponential-relations/Clients.lean#L53-L94) and [definitions](../../projects/exponential-relations/Questions.lean) |
| [Beyond the tree](outside/Beyond-the-tree.pdf) | For $d\ge2$ an integer and $c>2$ real algebraic, let $x$ solve $e^x+e^{x^d}=c$ on the positive axis. Keeping both $x$ and $e^x$ for every row, when is the combined list independent? | [Five applications](../../projects/exponential-relations/Clients.lean#L149-L180) and [definitions](../../projects/exponential-relations/OutsideQuestions.lean) |
| [When exponential sums overlap](blocks/When-exponential-sums-overlap.pdf) | For a family of sums, which shifts of the exponents reproduce the same constraint? | [Seven applications](../../projects/exponential-relations/Clients.lean#L183-L195) and [row hypotheses](../../projects/exponential-relations/BlocksQuestions.lean) |

The other nine applications concern [logarithmic digits](../../projects/exponential-relations/Clients.lean#L102-L145). Their illustrated treatment is in [Reading a number in logarithms](../../projects/log-digits/Reading-a-number-in-logarithms.pdf).

## How to compare the notes to the code

The notes describe the stand-alone builds made while studying each family. For this release the four families use [one shared Lean project](../../projects/exponential-relations/). Its `MathLab` directory contains the same implementation files. The `Questions` and `Proof` modules for the last two notes carry the prefixes `Outside` and `Blocks`. Use [Clients.lean](../../projects/exponential-relations/Clients.lean) for the actual target names, especially when an older note refers to a separate `bridge` file. Older development builds that edited upstream support files are unnecessary here. The combined check uses the unmodified proof export hosted by Andrew Sutherland.

Statements beyond the named targets, including supplementary series calculations, have written proofs or numerical evidence as indicated in the notes. Each directory includes the manuscript as `Signals.tex`. The PDFs add running heads and navigation. The [pair](cycles/pair.py), [root array](outside/nearby.py) and [series](blocks/series_integers.py) programs are numerical illustrations. For the optional ball-arithmetic cross-checks, use Python 3.12 with `python-flint==0.9.0`.
