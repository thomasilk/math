# A message in the number 2

Start with the [illustrated explanation](A-message-in-the-number-2.pdf) or the [offline encoder](experiment/Encode.html). In the encoder, switch lookahead off for “Lyra” and inspect steps six and seven. The sender's choice of digit sequence carries the information. The bare number 2 does not reveal the message.

A spelling is a sequence of nonnegative integers b with bounded positive tails x and exp(xᵢ) = xᵢ₊₁ + bᵢ + 2. A message over m symbols prescribes bᵢ modulo m. At a positive target t, all messages can be represented exactly when exp(t) − t ≥ m + 1. At t = 2 the largest alphabet has size four. These are the least possible caps on the written digits.

| Number of symbols | Current and past | One more symbol | All future |
| --- | ---: | ---: | ---: |
| 1 | 5 | 5 | 5 |
| 2 | 29 | 29 | 29 |
| 3 | 111 | 110 | 110 |
| 4 | 374 | 371 | 371 |

This worked application grew out of studying [the OpenAI discrepancy theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L401). The bounds here need only elementary analysis. I make no claim of priority. The last part of the note constructs a continuum of algebraically independent digit series using elementary gap arguments. That part and its use of [Breuer and Simon](https://arxiv.org/abs/1002.0823v2) are written arguments. They are outside the formal targets.

## Read the statements first

- [Questions.lean](Questions.lean) states the nine results using Mathlib. In Prices and AllFuture, the target 2 is in the definition of Writes.
- [Proof.lean](Proof.lean) proves the statements. The definition of delay quantifies over one rule before the message is chosen.
- [MessageUniversal](MathLab/MessageUniversal.lean) gives the threshold. [MessageLift](MathLab/MessageLift.lean) treats an individual input including strict and equality cases.
- [MessageTile](MathLab/MessageTile.lean), [MessageEncoder](MathLab/MessageEncoder.lean) and [MessagePlans](MathLab/MessagePlans.lean) give the constructions. [MessageFuture](MathLab/MessageFuture.lean) constrains causal rules using two continuations.
- [MessageGrid](MathLab/MessageGrid.lean) bounds exponentials by repeated squaring. [MessageEliminate](MathLab/MessageEliminate.lean) proves that an actual branch survives the finite tests. [MessageObstructions](MathLab/MessageObstructions.lean) and [MessageOne](MathLab/MessageOne.lean) evaluate the obstructions in the kernel. [MessageSharp](MathLab/MessageSharp.lean) combines upper and lower bounds.
- Some supporting modules also contain results about transcendence. No discrepancy or Schanuel assumption appears in these nine statements.

## Verification

The [fresh Lake build](checks/build.txt) compiled 78 modules with pinned imported packages already present. The [local replay](checks/replay.txt) imported each module's checked dependencies. [Nine conclusions](targets.txt) were exported with their reachable proof dependencies. [Two builds](checks/export.txt) gave the same decompressed SHA-256. [Nanoda](checks/nanoda.txt) accepted 16,994 declarations using only propext, Classical.choice and Quot.sound.

A [Lean control](checks/negative-lean.txt) changed only the answer 371 to 374 in the question, then ran the original proof. It failed at precisely the expected application of sharp. Separately, an [export control](checks/negative-export.txt) changed the shared expression for that branch in a temporary stream. Nanoda rejected it. Both controls are distinct from the successful checks.

To reproduce, use Bash, elan and the pinned Lean 4.34.1 toolchain. Dependencies and [licenses](licenses/README.md) are recorded. Start in the archive root. The Mathlib cache command needs network access the first time.

~~~bash
sha256sum -c --quiet SHA256SUMS
lake exe cache get
bash check.sh lean
~~~

To run the independent checker, build [lean4export revision 076e8e57](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) using Lean 4.34.1, and [Nanoda revision 0da9f98f](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with Cargo in release mode. Set both variables to absolute binary paths. The script writes its export under work/. It prints the decompressed digest and runs Nanoda with the included axiom allowlist.

~~~bash
export LEAN4EXPORT=/path/to/lean4export
export NANODA=/path/to/nanoda_bin
bash check.sh export
~~~

The digest observed in this study is 870d1731be575fd52c1ff2048143c17085fde1a95f3bdf7353483565b45df2de. This identifies a particular export. Rechecking relies on the statements, the exporter, the checker and the configured foundations.

## Numerical checks

[engine.js](experiment/engine.js) uses outward-rounded integer intervals, the Taylor series at x/128 and seven squarings. Input is limited to 40 UTF-8 bytes or 160 symbols. An undecided comparison triggers a precision increase and ultimately an explicit error. The interface displays only a finite prefix with a continuation of zero message symbols. The receiver recovers residues and cannot certify a spelling from those residues alone.

The [Arb cross-check](checks/arb.txt) tested all interval plans and obstructions, then 11,760 steps for 254 inputs. Use Python 3 with python-flint 0.9.0 and Node.js 20 or later to run it. The [offline browser checks](checks/browser.txt) covered text, raw symbol alphabets, both delays, error handling and keyboard controls. These tests do not formalize the browser code.

~~~bash
bash check.sh examples
~~~

[Signals.tex](Signals.tex) contains the manuscript. Running heads, pagination and bookmarks were added to the final PDF after typesetting. The experiment embeds local fonts and their licenses. Compiled proof files, checker binaries and the Mathlib cache are omitted.

