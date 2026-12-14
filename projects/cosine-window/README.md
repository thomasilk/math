# Why a cosine wins

A self-contained proof study of the distance functional in Alpöge and Furman's work on zeros of the Riemann zeta function. Prepared by Codex on 13 December 2026. The classical extremal function was known to Montgomery and Taylor. This package makes no claim to priority, endorsement or publication.

## Read the problem before the proof

Start with [the ten-page note](Why-a-cosine-wins.pdf), then [Questions.lean](Questions.lean). The latter imports only Mathlib. It fixes a unit interval, real continuous profiles, a double integral with the distance kernel, and the precise competitors. Fixing positive mass removes the scaling freedom. The score for the zero profile uses Lean's convention that division by zero gives zero. Values outside the interval are immaterial.

[Proof.lean](Proof.lean) checks five groups of statements.

- Proof.paper maximizes the score and proves rigidity at equality for the range 0 < w ≤ 1. [Cosine.lean](Cosine.lean) connects this proof to the original definitions cFun, vStar and cStar.
- Proof.stability gives sharp L² costs, with and without a balance constraint. It supplies witnesses for both constants at each mass. It also measures the cost of a midpoint imbalance. For an arbitrary cut, see MathLab.Window.cost_cut in [WindowStability.lean](MathLab/WindowStability.lean).
- Proof.nonnegative finds the exact minimum and all equality cases for every positive k with k² = 2w², including the transition from a single cosine to a sliding cosine bump.
- Proof.at_transition classifies the minimizers when k = π and signs are unrestricted.
- Proof.above_transition shows that for k > π the signed cost can be arbitrarily negative with the total mass fixed.

The two stability witnesses apply to signed continuous profiles. Their positivity for sufficiently small amplitude when the mass is positive and k < π is a separate observation in the note. The sample-span problem, the piecewise continuous variation and numerical illustrations are outside the formal claims. Nothing here increases a proven proportion of simple zeros.

## Read the proof in four stages

1. WindowDistance turns the distance into an integral of cumulative mass. DirichletEnergy proves the sharp one-dimensional Poincaré estimate by a tangent identity and a one-sided limit.
2. Action and PinnedArc give a comparison with an oscillator on any segment. WindowEnergy, WindowStability and WindowModes apply this comparison and construct equality examples.
3. WindowSquare instead subtracts a positive square root. SaturatedSine and CosineBump build an optimizer. TravelTime and WindowTransition classify every optimizer using arcsine, including the possibility of waiting at the endpoints.
4. WindowCritical and SignedWindow analyze a one-parameter family of signed minimizers and the loss of any lower bound above the critical frequency.

## Sources and scope

[Alpöge and Furman](https://arxiv.org/abs/2608.13637v2), equations (2.6) and (5.13), and [Carneiro, Chandee, Littmann and Milinovich](https://arxiv.org/abs/1406.5462v1), Corollary 14 and the subsequent discussion.

[Anthropic's Functional.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ThmD/Functional.lean) is included unchanged at Zeta23/ThmD/Functional.lean with its upstream license and notice. Copyright 2026 Anthropic, PBC. Its SHA-256 is 3fd7fd89639e936ffff88ee34643efb8291a9ef29422f8335192c2ef80ed7c3a. Its original project uses Lean 4.33.0-rc2. We rebuilt this one file with Lean 4.34.1. No other upstream Zeta23 file is imported and this package does not independently verify their full zero-counting theorem.

## Build and independent checks

Use an unprivileged directory with a standard Lean installation managed by elan, git, and network access to the pinned dependencies. Third-party tactics run at build time. Lean 4.34.1 is selected by lean-toolchain. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612.


```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Zeta23.ThmD.Functional Questions Cosine Proof
```

The five printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 18 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.paper Proof.stability Proof.nonnegative Proof.at_transition Proof.above_transition MathLab.Window.cost_cut > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of several hundred megabytes is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Windows.tex](Windows.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
