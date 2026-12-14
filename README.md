# Math

Mathematical questions, worked proofs and Lean 4 source. Pick a question, try a small example and follow the argument to the exact statement the computer checked.

[Results and sources](RESULTS.md) · [Statements in Lean](verification/statements/) · [Verification](VERIFICATION.md) · [Credits and provenance](CREDITS.md)

## A puzzle you can check by hand

A message has three parts, A, B and C. Each is a five-bit string. One reader sees AB, one sees AC and one sees BC. Each reader may see **at most 32 different pairs** across the entire collection. How many different messages can it contain?

**Exactly 164.** Here is a construction. Label six of the strings 0 through 5. The rows below represent B and the columns represent C. Use every filled square.

```text
      A = 0, 1, 2, 3 or 4            A = 5
          0 1 2 3 4 5              0 1 2 3 4 5
        0 ■ ■ ■ ■ ■ ■            0 ■ ■ · · · ·
        1 ■ ■ ■ ■ ■ ■            1 ■ ■ · · · ·
        2 ■ ■ ■ ■ ■ ■            2 · · · · · ·
        3 ■ ■ ■ ■ ■ ■            3 · · · · · ·
        4 ■ ■ ■ ■ · ·            4 · · · · · ·
        5 ■ ■ ■ ■ · ·            5 · · · · · ·
```

BC sees 32 pairs because the smaller pattern fits inside the larger one. AB and AC each see $5\cdot6+2=32$ pairs. That gives $5\cdot32+4=164$ messages. The hard part is ruling out 165, even if the designer uses all 32 strings.

This is a special case of a problem studied by [Andrew Frohmader](https://arxiv.org/abs/1006.4689v1). The accompanying proof uses a direct count of repeated pairs.

[Read the illustrated proof, pp. 12–15](projects/partial-views/What-can-a-measurement-hide.pdf) · [See the precise maximum in Lean](projects/partial-views/MathLab/InfoThirtyTwo.lean#L86) · [Try other budgets offline](projects/partial-views/experiment/Measure.html)

## Seven more ways in

| Question | Result |
| --- | --- |
| [Can every edge of a tetrahedron use a different wave test?](projects/weighted-waves/) | Yes. Any six powers work and a fifth point is impossible. Mixing two powers separately for each pair lets infinitely many points pass. [Try the six edges](projects/weighted-waves/experiment/Waves.html). |
| [Can one measurement control a list of eigenvalues?](projects/finite-spectra/) | A rule for replacing a finite list, counting repeated values. In one example, each added entry removes exactly one shared invariant subspace. [Fill five slots](projects/finite-spectra/experiment/Poles.html). |
| [Why can four ticks preserve something that five cannot?](projects/delayed-feedback/) | In a family of shifts with feedback every sixth step, the greatest common divisor decides the answer. [Try the switch](projects/delayed-feedback/experiment/Delay.html). |
| [Can a few unusually small powers control every rank-one change?](projects/lower-limit/) | A lower limit suffices in a criterion for operators. This covers an oscillating case singled out by Bračič and coauthors. |
| [How much can two calculations have in common?](projects/overlap/) | The calculations starting with the real logarithms of 6 and 2, and of 15 and 5, share precisely the numbers algebraic over $\mathbb Q(\log 3)$ after algebraic closure. The argument uses OpenAI’s discrepancy theorem. |
| [How much can five buttons light?](projects/sharp-translates/) | Exact bounds for choosing moved copies of a subspace, even when some inputs are forbidden. [Try the button puzzle](projects/sharp-translates/experiment/Reach.html) or compare the [earlier estimate](projects/few-translates/). |
| [Can a statement about zeta zeros be written with whole numbers?](projects/common-multiples/) | An inequality for least common multiples, starting at 4, is equivalent to the Riemann hypothesis. The proof here proves the equivalence. |

The [full guide to the results](RESULTS.md) includes the hypotheses, scope of verification, earlier work and links to the statements. Each directory under [projects](projects/) is a separate Lake project. Its README gives the route through the proof. Download the HTML experiments and open them locally to use them.

## What has been checked?

Lean checks each formal deduction. A separate checker, Nanoda, checks the exported proof terms including their dependencies. Some statements are implications. For four projects using a theorem of OpenAI, there are additional checks that apply the implications to its published proof. Informal explanations, examples beyond the formal statements and numerical experiments are separately identified.

To inspect the local file digests with Python 3.11 or later, run `python3 verify.py files`. See the [fresh build transcripts](verification/rebuild/) for the actual checks or the [reproduction guide](VERIFICATION.md) to run them yourself.

## Authorship and status

This is an independent, AI-assisted collection on the personal account of [thomasilk](https://github.com/thomasilk). OpenAI Codex developed the accompanying derivations, formalizations and explanations at the account holder’s request. Earlier research and reused code are credited [here](CREDITS.md) and with each project. No independent human peer review, claim of historical priority or endorsement by the cited authors is implied.

Corrections are welcome. A useful report names the project, theorem or page, explains the discrepancy and gives a source, calculation or reproducible counterexample when available.
