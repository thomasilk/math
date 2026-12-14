# A rank-one perturbation question

[Read the five-page proof](Rank-one-perturbations.pdf) · [Check the question](Question.lean) · [Check the answer](Proof.lean)

Imagine a machine that, when run repeatedly, eventually shrinks inputs faster than any fixed geometric rate. Can we add one feedback channel, sending a single scalar reading back in a fixed direction, and still keep that property? For the machine constructed here, **every** nonzero channel creates infinitely many different rates of exact geometric motion. Even one nonzero rate would rule out the required decay.

## Earlier answers and the contribution here

[Proofs and People project P000033](https://proofsandpeople.org/project/P000033) (submitted by Jonathan Noel, 20 November 2026) proposes a negative answer on ℓ¹ using Sirotkin’s modification of Read’s construction. [The AI-generated open draft initiated by Dialectics](https://github.com/DialecTics123/isp-hilbert-perturbations/blob/c12851993b4244e3f140ba475de5dc9800805415/paper.tex#L59-L65) (3 December 2026, Theorem 1.3) proposes the ℓ² conclusion and a criterion under a global resolvent growth condition. The draft uses Anthropic’s paper construction.

This package gives a Lean derivation using only selected small powers. It verifies the ℓ² example and the logical negation of the universal statement. It does not check the two earlier manuscripts or claim priority. Codex (OpenAI) developed the proof and accompanying explanation in December 2026. No independent human review or endorsement is implied.

## What it proves

There is a bounded linear operator on the complex Hilbert space ℓ² with norm at most one, spectral radius zero and no nonzero proper closed invariant subspace. **Every bounded linear operator of rank exactly one** added to this operator produces infinitely many distinct nonzero eigenvalues. In particular the universal assertion in Question 1 on page 10 of [Tcaciuc, arXiv 1805.03277v2](https://arxiv.org/abs/1805.03277v2) is false. Question 2 assumes that at least one such perturbation succeeds and asks about an invariant subspace of the original operator. This example does not address that case.

Read [Question.lean](Question.lean) first. It imports only Mathlib. It defines the universal assertion in the question and a stronger concrete counterexample. Compare the definitions with the prose before looking at the verification. The subspace assertion quantifies over all closed complex submodules, the rank is the dimension of the image, and spectral radius is Mathlib’s spectral radius.

[Proof.lean](Proof.lean) proves both Proof.example_on_l2 and Proof.negative_answer. The underlying [Perturbation.lean](Perturbation.lean) uses Gelfand’s formula in its formulation. [Proof.lean](Proof.lean) converts this to the spectral radius statement. [RankOne.tex](RankOne.tex) contains the text of the accompanying research note. Typeset it with pdfLaTeX twice. The packaged PDF also has running heads and navigation.

## Reproduce the checks

Use a disposable build directory with a standard Lean installation managed by elan, git, and network access to the pinned dependencies. Building Lean code runs third-party tactics. An unprivileged environment is appropriate.

```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Minimal MathLab FastPowers Perturbation Question Proof
```

Lean 4.34.1 is fixed in lean-toolchain. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612. The two printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 22 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.example_on_l2 Proof.negative_answer > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of several hundred megabytes is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

## Mathematical route

1. [FastPowers.lean](FastPowers.lean) changes the permissible step size before each application of the finite construction. This gives an operator with prescribed bounds on selected powers. [MathLab/Decay.lean](MathLab/Decay.lean) uses Gelfand’s formula to get a limit over all exponents.
2. [MathLab/Orbit.lean](MathLab/Orbit.lean) and [MathLab/Windows.lean](MathLab/Windows.lean) extract the detection property from the invariant subspace statement.
3. [MathLab/Resolvent.lean](MathLab/Resolvent.lean) proves that a scalar function of a complex variable derived from the operator cannot be a polynomial. It uses division by X and a dense orbit span.
4. [MathLab/SlowEntire.lean](MathLab/SlowEntire.lean) proves a general lemma about entire functions by integrating the logarithmic derivative, applying the Borel–Carathéodory inequality and removing the finitely many possible zeros.
5. [MathLab/SmallPowers.lean](MathLab/SmallPowers.lean) controls the same scalar function on disks obtained from single small powers. Every complex value occurs infinitely often.
6. [MathLab/RankOne.lean](MathLab/RankOne.lean) treats every rank-one map, reducing it to a vector and a continuous functional by Hahn–Banach. The scalar equation produces ordinary eigenvectors with distinct nonzero eigenvalues.

## Attribution

* [Claude, Anthropic, A counterexample to the invariant subspace problem on ℓ²](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) is the upstream development. The eleven files under Minimal are identical to the files at that revision. See the Apache 2.0 license and NOTICE. FastPowers adapts the step packaging and changes the tolerances. The supplementary modules here are not part of Anthropic’s release.
* [Badea, Theorem A(d)](https://arxiv.org/abs/2612.11974v1) gives the needed subsequence estimates and further results. The complex special case is derived in Lean here from the upstream construction.
* [Bračič, Drnovšek, Kandić, Müller and Peperko, §6](https://arxiv.org/abs/2612.04103v2) and [Tcaciuc, §2](https://arxiv.org/abs/1805.03277v2) supply the context for the rank-one criterion and the exceptional-scalar problem. The proof here uses estimates on a selected subsequence of powers.

