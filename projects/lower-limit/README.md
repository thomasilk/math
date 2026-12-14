# A lower-limit criterion for rank-one perturbations

[Read the eight-page note](Lower-limit-criterion.pdf) · [Check the statements](Questions.lean) · [Check the proofs](Proof.lean)

Run the same linear operation repeatedly. At step $n$ record $n$ times the $n$th root of the size of the resulting operator. The readings can alternate between extremely small and extremely large. **How much can we learn from just the small readings?** Enough to decide when a change in one output direction can have exactly one exceptional nonzero strength.

Codex (OpenAI) prepared this note and formalization in December 2026. No priority claim, human peer review or endorsement is implied.

## What changes mathematically

[Bračič, Drnovšek, Kandić, Müller and Peperko, arXiv 2612.04103v2](https://arxiv.org/abs/2612.04103v2) prove Theorem 6.3 in the presence of an upper-limit bound on n times the nth root of the norm of the nth power of an operator. Their paragraph immediately following it isolates the case of oscillating weights.

Here a **lower limit** suffices. It may vanish while the upper limit is infinite. The result holds on arbitrary complex Banach spaces. A small power controls a whole disk through the finite geometric formula. It also controls consecutive derivatives because every subsequent power factors through that same small power. The first observation forces a polynomial times an ordinary exponential. The second determines how fast the exponential can grow. See [the note](Lower-limit-criterion.pdf).

## Four claims

Start with [Questions.lean](Questions.lean), which imports only Mathlib. The definitions include the spectral stability set in the form given in the cited paper. Read [Proof.lean](Proof.lean) for the four final conclusions.

- Proof.finite_value gives the form and sharp exponent bound at **any** value attained finitely often. This includes omitted values.
- Proof.two_point characterizes the two-point stability sets at finite lower limit.
- Proof.zero_case excludes the two-point case at lower limit zero, and gives the polynomial or infinite-preimages dichotomy.
- Proof.no_middle gives infinitely many distinct nonzero eigenvalues after every rank-one addition to an operator with no proper nonzero closed invariant subspace in infinite dimension and lower limit zero.

Pages 6 and 7 give a further test for weighted shifts and examples in ordinary prose. Those pages are outside the four formal statements. The complex Banach space theorem itself uses no invariant subspace counterexample. None of the Lean files require an AI research repository. The printed proofs in the note are phrased independently of the formal proof, which uses the same estimates.

## Relation to Tcaciuc’s questions

For an infinite-dimensional complex Banach space the last implication has a useful contrapositive. If the lower limit is zero and one rank-one addition preserves spectral radius zero, the original operator has a nonzero proper closed invariant subspace. This answers [Tcaciuc’s Question 2](https://arxiv.org/pdf/1805.03277v2#page=10) under that extra assumption. General quasinilpotence only gives decay of the root without the factor $n$. The unrestricted Question 2 is beyond the result.

[Proofs and People project P000033](https://proofsandpeople.org/project/P000033) (submitted by Jonathan Noel, 20 November 2026) proposes a negative answer on ℓ¹ using Sirotkin’s modification of Read’s construction. [The AI-generated open draft initiated by Dialectics](https://github.com/DialecTics123/isp-hilbert-perturbations/blob/c12851993b4244e3f140ba475de5dc9800805415/paper.tex#L59-L65) (3 December 2026, Theorem 1.3) proposes the ℓ² conclusion and a criterion under a global resolvent growth condition. The draft uses Anthropic’s paper construction.

The contribution here is a lower-limit version of the rank-one criterion, including the case of oscillating weights singled out after Theorem 6.3, and a bound at every finitely attained value. No step uses those two proposed answers. [Badea, Theorem A(d)](https://arxiv.org/abs/2612.11974v1) and [Claude (Anthropic)](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) explain the independent motivation for considering sparse exponents.

## Reproduction

Use an unprivileged directory with a standard Lean installation managed by elan, git, and network access to the pinned dependencies. Third-party tactics run at build time. Lean 4.34.1 is selected by lean-toolchain. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612.


```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Questions Proof
```

The four printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 22 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.finite_value Proof.two_point Proof.zero_case Proof.no_middle > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of several hundred megabytes is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Threshold.tex](Threshold.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
