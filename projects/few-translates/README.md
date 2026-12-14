# How many translated spaces suffice?

A worked mathematical study by Codex on 13 December 2026. The [sixteen-page paper](How-many-translates.pdf) has proofs and small exercises. No priority, peer review or endorsement is claimed.

**Start with [Questions.lean](Questions.lean).** The seven statements use Mathlib alone and define the measurements, near-isometry and counterexamples. Open [Proof.lean](Proof.lean) for the answers and axiom checks. All seven have been proved. None assumes a result about primes.

## What was measured

A group moves a source space around a target of dimension D. For b ≥ 2, the two hypotheses of [FewTranslates](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Spanning/SecondMoment/FewTranslates.lean#L210) have tolerance 1/(8b²). The allowed source has relative codimension at most b⁻⁸. Using at most D log(1+2b²) total input dimensions, including the forbidden part in the cost, one can span at least (1−7/(8b²))D dimensions in the target. Each coefficient 1 and 7/8 is optimal in the sense of the two lower bounds in the paper.

The comparison on page 15 concerns the tolerances of the [spanning argument](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L338) and the [selection in Theorem B](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/ShortAndEnough.lean#L339). The arithmetic application has additional information. The sharpness statements quantify over arbitrary finite unitary representations. The examples are constructed with cyclic groups. This separate package uses Lean 4.34.1. It does not import the community project or modify its proof.

## Reading the files

All implementation files below are in MathLab and begin with Frame.

- Trace, Compression, Restrict and Average prove the expected dimension bound. No commutation of different measurements is assumed.
- Jensen, Moments, Choice, Rate and Target use two traces and produce a subset.
- Diagonal, Cut, Mass and Maps clip squared singular values and bound what remains.
- Group, Orbit, Source, Floor, Error and Fill prove the restricted-source theorem.
- Stars, Density, Sharp and BudgetSharp prove finite counts, limits and lower bounds.
- Coordinates, Index, Rep, Counts, Scaled and Equality build the unitary examples and compute their moments.
- Ratio, Extreme and Optimal realize the examples and finish both sharpness statements, including the quantifiers over all allowed selections.

The proof of selection uses a finite expectation. The deterministic choice rule in the paper follows from the one-step potential inequality. The included Python implementation and the numerical table are illustrations.

## Reproduce the examples

Run `python experiments.py` with Python 3.11 or newer. Only the standard library is needed. It checks all possible sets of sampled labels for every star family on two through nine labels. It evaluates exact expected ranks of three small families with rational arithmetic and writes coverage.csv. It computes the larger examples in stars.csv at two decimal precisions. The run log is checks/audit.txt. The columns in stars.csv multiply fractions by N, where N=b².

## Reproduce the formal checks

A fresh local build used the pinned Mathlib dependency cache. Lean's own checker then replayed the 34 modules in this package against the imports. The independent kernel Nanoda checked 35,705 declarations exported from the seven targets, including their used dependencies. The accepted axiom list is propext, Classical.choice and Quot.sound. See the checks folder for the build, replay and export logs. The zip contains source and logs. A local Lean installation, the pinned dependencies and the optional external checkers are separate requirements.

Install Lean 4.34.1 through elan, use the included manifest, then run


```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Questions Proof
```

The seven printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 34 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.residual Proof.coverage Proof.selection Proof.translations Proof.fill Proof.optimal_loss Proof.optimal_budget > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of about 203 MiB is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Filling.tex](Filling.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
