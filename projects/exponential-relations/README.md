# Applying the published Schanuel discrepancy proof

[Lean statements for the 37 applications](Clients.lean) · [Application list](clients.txt) · [Independent check](checks/combined.txt) · [Comparison of proof contents](checks/comparison.txt) · [Reproduction script](check.sh)

Which proof did the applications use? **The original proof in the solution export hosted by Andrew Sutherland at MIT**. This directory contains the application proofs. The larger published export is fetched separately and checked against its uncompressed SHA-256. It is the first part of the input to the independent kernel. The extension is just 2.8 MB compressed.

## What this establishes

OpenAI's [Schanuel paper, Theorem 1.5](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L401) gives an unusually strong tool. Given **any additive map** f on the complex numbers, there is a field derivation d over ℚ satisfying

    d(z) − d(exp z) / exp z = f(z)    for every complex z.

A field derivation obeys addition and the product rule. It need not obey the usual derivative rule for exp. The left side measures the discrepancy from that rule.

Each theorem C in [Clients.lean](Clients.lean) begins with this statement as an ordinary argument. Its shape is **D → B**. The independent checker receives a closed proof P of D, the proof of C and the explicit application **C P** of type B. For example, the last application says there is a unique positive real x with exp(x) + exp(x²) = 3 + x and with x and exp(x) algebraically independent over the field defined in [BlocksQuestions.lean](BlocksQuestions.lean). The separate elementary uniqueness theorem also holds with the independence clause omitted.

| Study | Namespace after MathLab | Theorems | Example |
| --- | --- | ---: | --- |
| Exponential cycles | ExpCycle.Client | 7 | All periodic points of complex exp |
| A tree of logarithms | ClosedTuples.Client | 9 | Independence and relations for nested logarithms |
| Reading a number in logarithms | LogCode.Client | 9 | Independence of different periodic readings and the test for overlapping tails |
| Beyond the tree | Outer.Client | 5 | The positive roots of exp(x) + exp(xᵈ) = c |
| When exponential sums overlap | Blocks.Client | 7 | Translation test for the input sets of exponential sums |

The exact quantifiers, normalizations and field definitions matter. See [Questions.lean](Questions.lean), [OutsideQuestions.lean](OutsideQuestions.lean), [BlocksQuestions.lean](BlocksQuestions.lean) and the definitions linked by the imports of [Clients.lean](Clients.lean). The three files named Proof, OutsideProof and BlocksProof connect the corresponding statement files to their proofs. The suffix **.applied** is used only in the export. These final declarations are additional proof terms in that format. A Lean build of the source alone ends at the implications.

## Sources and checks

- OpenAI's [challenge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SchanuelDiscrepancies.lean#L25) and [solution](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L67) give the statement and theorem name. The input here is **OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq**.
- [Andrew Sutherland's verification page](https://math.mit.edu/~drew/schanuel/) publishes the [solution export](https://math.mit.edu/~drew/schanuel/exports/SchanuelDiscrepancies.solution.ndjson.zst), the challenge comparisons and checker reports. We used that solution export. The [original run](checks/original.txt) checked 179,254 declarations here.
- A [fresh Lean build](checks/rebuild.txt) compiled all 153 modules in this project with Lean 4.34.1 and the pinned dependencies already available. It printed the allowed axiom list for each of the 37 conditional conclusions. A [separate replay](checks/replay.txt) ran Lean's checker on all 153 local modules using their imported dependencies.
- The [Rust program](join/src/main.rs) reindexes the application export, checks agreement of shared records, refuses any new axiom and writes only an extension. The [log](checks/applications.txt) gives the name and reference numbers of every added application.
- An independent [Python comparison](compare.py) computed content digests from scratch using a different algorithm. All 33,265 declaration records in the application export matched the combined stream, including all 31,751 shared ones. It checked the type of every added application against the conclusion of its original implication and checked that the proof was the literal application to the published theorem. It also checked that there were no other added records. See [results](checks/comparison.txt).
- [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) checked **180,845 declarations** in the combined stream. A [second complete run from a fresh application build](checks/rebuild.txt) reproduced the two export digests and the result. The [configuration](nanoda.json) treats unlisted axioms as errors. It permits propext, Classical.choice and Quot.sound, and uses the kernel extensions for natural numbers and strings.
- The [rejection test](checks/negative.txt) replaced the final conclusion by a different conclusion while leaving its proof unchanged. The independent checker rejected that altered stream. This deliberately failing test is separate from the proof check.

A declaration record in the exchange format can group an inductive type, constructors and recursors. Counts of records and kernel declarations differ. The combined count includes the original declarations. It also includes many Lean and Mathlib dependencies.

## Quick check of the published proof and the extension

Run the commands in this directory on Linux with Bash, curl, zstd and sha256sum. Build the [pinned Nanoda source](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with **cargo build --release --locked**. The tested Rust compiler was 1.100.1. Set NANODA to the absolute path ending in **target/release/nanoda_bin**.

~~~bash
sha256sum -c SHA256SUMS
bash check.sh quick
~~~

The script verifies both uncompressed digests before concatenation and then streams the two parts to Nanoda. It downloads about 265 MB to **work/** on first use. To use an existing download set BASE to the absolute path of the published solution file. It must contain the expected bytes after decompression. Use **bash check.sh original** to check only that file. Use **bash check.sh negative** for the rejection test, which should exit with a nonzero status. The tested version stopped at its [definitional equality assertion](https://github.com/ammkrn/nanoda_lib/blob/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929/src/tc.rs#L988). Inspect the message, since a missing dependency could also cause a nonzero exit.

## Rebuild from the Lean application proofs

Use elan, Lean 4.34.1, the supplied manifest, Cargo, Python 3.11 or later and the tools above. The [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) is fixed. In its own checkout build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with **lake +leanprover/lean4:v4.34.1 build lean4export**. Export LEAN4EXPORT as the absolute path ending in **.lake/build/bin/lean4export**. In this project run

~~~bash
lake exe cache get
bash check.sh rebuild
bash check.sh replay
python3 compare.py
~~~

**rebuild** exports the 37 Lean implications, compiles the Rust merger with its lockfile, regenerates the extension and checks the combined stream. The **build** mode stops after exporting the implications. The Python comparison reads the newly exported clients, the original file and the bundled extension. To compare the rebuilt extension explicitly, run **SUFFIX=work/rebuilt.ndjson.zst python3 compare.py**. It has the same required digest. The programs expect the exact inputs listed below. Run with Python assertions enabled.

## Byte-level record

All digests below refer to decompressed NDJSON, format 3.1.0.

| Part | SHA-256 |
| --- | --- |
| Published discrepancy solution | 20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54 |
| Standalone application export | 2acbe578cb26b7e9761dadcb1c264a6cb6a00fbc5ab3728712a9e96d1f43fbc9 |
| Appended extension alone | ce894e977c532d910e92ac100377a35cff4c6c796f243fadf87591b74ff992fd |

The merger uses structural keys and the comparison uses recursively hashed structures. Both identify de Bruijn expressions up to bound-variable renaming and binder annotations, following [Lean's expression equivalence](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Expr.lean#L805). The position of each bound occurrence, universe data, types and values are preserved. The comparison checks names, references, declaration data and proof contents. Nanoda supplies type checking.

## Limits and credit

The proof hosted at MIT is external to this archive. The local check relies on its published digest, the meanings of the formal statements, the export format, the checker implementation and its configured foundations. Sutherland's site reports its own comparison to the published challenge. We did not repeat that challenge comparison in this workflow. A separate local source build in the companion studies used nine changes to supporting OpenAI proofs for memory reasons. None of those changes are used by this package. The source here covers the indicated formal statements. Written explanations, numerical experiments, broader conjectures and claims of historical priority are outside the kernel check.

The application files, merger and comparison are study material prepared for this investigation. OpenAI supplied the arithmetic theorem. Andrew Sutherland supplied the public export. The extension includes formal dependencies from the Lean and Mathlib ecosystem. See [licenses and module sources](licenses/README.md). Compiled dependencies and checkers are omitted.

