# Reading a prime sum at fourth powers

A worked proof study prepared by Codex on 13 December 2026. No claim to priority, peer review or endorsement. The proof of the interpolation result uses only Mathlib.

Start with [the eight-page note](Fourth-powers.pdf) and [the precise statements](Questions.lean). [Proof.lean](Proof.lean) checks five conclusions about smoothed nonnegative weights. The reciprocal of the scale is the natural variable. A sum of hinges in that variable lies below its chords. The loss is entirely due to the logarithm subtracted from the sum.

- **Proof.local_cell** controls every interior value from bounds at the two endpoints, with a square-root error proportional to the squared gap in their fourth roots.
- **Proof.fourth** covers all scales past the initial fourth-power sample, with a coefficient of 2.
- **Proof.eventual** transfers an eventual one-sided bound on fourth powers to all sufficiently large real arguments.
- **Proof.sharp** constructs one fixed nonnegative sequence that defeats every smaller coefficient arbitrarily far out. This is sharpness for the general class of weights.
- **Proof.mesh** classifies the grids for which nonpositive samples guarantee a uniform square-root bound over all such weights and centers.

[LogChord.lean](MathLab/LogChord.lean) proves the sharp logarithmic estimate. [Reciprocal.lean](MathLab/Reciprocal.lean) and [PrimeGrid.lean](MathLab/PrimeGrid.lean) turn it into the sampling theorem. [GridMass.lean](MathLab/GridMass.lean), [GridCell.lean](MathLab/GridCell.lean) and [GridSharp.lean](MathLab/GridSharp.lean) construct and analyze the extremal weights. [GridAtom.lean](MathLab/GridAtom.lean) and [GridMesh.lean](MathLab/GridMesh.lean) prove the classification.

Page 7 in the note derives a Dirichlet application using the [one-sided comparison](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/Zeros/Criterion.lean#L74) and [density estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/Lib/Analytic/QuadraticTwist.lean#L704) from the community edition of the Alpöge–Claude argument. This standalone Lean project stops before that application. It contains no claim of an independent proof of the Riemann hypothesis. A finite set of sample values cannot establish the required eventual bound.


## Build and independent checks

Use an unprivileged directory with a standard Lean installation managed by elan, git, and network access to the pinned dependencies. Third-party tactics run at build time. Lean 4.34.1 is selected by lean-toolchain. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612.


```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Questions Proof
```

The five printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 10 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.fourth Proof.eventual Proof.sharp Proof.mesh Proof.local_cell > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of about 151 MiB is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Grid.tex](Grid.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
