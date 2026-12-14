# Waves on a ball

[Illustrated proof](Waves-on-a-ball.pdf) · [Interactive example](experiment/Waves.html) · [Definitions and statements](Questions.lean) · [Proofs](Proof.lean) · [Independent check](checks/combined.txt)

**Pick six whole numbers, one for each edge of a tetrahedron.** On an edge marked $k$, take two plane waves, multiply one by the complex conjugate of the other, weight each point in the unit ball by $(1-\|t\|^2)^k$, and integrate. Can all six answers be zero?

Yes. You can even choose a target tetrahedron in advance. After rescaling, the six distances can be as close to its distances as you like. A fifth point is impossible, whatever numbers you write on the ten edges. Let each edge mix just two powers with its own positive coefficient, and an infinite row of points becomes possible.

Pages 1–4 of the [note](Waves-on-a-ball.pdf) explain the question and give a reproducible example. Download this directory and open [Waves.html](experiment/Waves.html) locally to vary the six powers, inspect the cancellation and try the infinite example. The example uses powers 0 through 5. The theorem allows arbitrary nonnegative integers.

## The exact rule

The points are frequency vectors in real Euclidean space of dimension $d$. For $q(t)=1-\|t\|^2$, edge $ij$ passes its test if

$$
\int_{\|t\|<1} q(t)^{k_{ij}}\exp\!\left(i\langle z_i-z_j,t\rangle\right)\,dt=0.
$$

With one common power the waves are mutually orthogonal in a single weighted space. At power zero this is ordinary volume. Choosing different powers gives a separate integral test for each pair. The distinction matters.

* In **odd dimension $d\ge 3$**, an assignment to ordered pairs is realizable exactly when there are at most $d+1$ points and the powers agree in both directions. Every realization is affinely independent. The length of an edge determines its power. In particular the sharp maximum is $d+1$ for each common power.
* Take any permitted assignment, any target points $w_i$ in a real inner product space, and $\varepsilon>0$. For every sufficiently large real $R$ there are passing points with $\|w_i-w_j\|<\|z_i-z_j\|/R<\|w_i-w_j\|+\varepsilon$ for $i\ne j$. Even a flat or repeated target works. Exact shapes can fail. Three passing points can approach a right triangle to arbitrary accuracy, though an exact right triangle would give a forbidden polynomial equation.
* Allow an edge to use its own strictly positive coefficients on $1,q,q^3$. In odd dimension $d\ge 1$ **every length greater than $\sqrt{(d+2)(d+4)}$ passes**. In dimension three the frequencies $2\pi j e$, for a unit vector $e$ and all nonnegative integers $j$, already work with just $1+cq^2$. The value of $c>0$ depends on the distance.
* The proof of the upper bound uses a polynomial that appears on slicing the ball in odd dimensions. The even-dimensional case, including the disk, remains outside this result. The mixture examples use a varying measure. They have no implication for an infinite orthogonal set under one common measure.

## How can the shape be so flexible?

At the right distances the positive and negative contributions of a wave balance. For each power, such distances keep recurring with bounded gaps. Enlarge the desired figure. Even a small relative tolerance now contains a usable distance for every edge. Before rounding, add a small common amount to all the squared distances between different indices. This preserves enough room for every choice to fit together, even near a flat figure. See pages 8–11.

A fifth point in dimension three would force four arrows from one point to be linearly dependent. The determinant of their matrix of inner products must vanish. It is a nonzero polynomial in the distinct lengths, even if some lengths coincide. To see the second claim, set each variable to 1. The matrix of twice the inner products has diagonal 2 and off-diagonal 1, so its determinant is 5.

The arithmetic step rules out **every** nonzero polynomial equation over the rationals among those distinct lengths. The result holds jointly across all the powers. Its proof assigns each allowed length a different response to differentiation and uses polynomial interpolation to vary one length at a time. Pages 14–22 give the details, including a stronger coefficient field and algebraic multipliers in the exponential equations.

## Find the exact statement

[Questions.lean](Questions.lean) imports only Mathlib. The integral is over the open unit ball with Euclidean volume. [Proof.lean](Proof.lean) connects the statements to the proof modules. [targets.txt](targets.txt) lists the fifteen names.

| Result in `Proof` | Main supporting files | Pages |
| --- | --- | --- |
| `slice`, `equation` | [Slicing](MathLab/WaveBall.lean), [integration by parts](MathLab/WaveParts.lean), [exact equation](MathLab/WaveTransform.lean) | 5–7 |
| `spacing`, `approximation`, `every_pattern` | [Rolle's theorem](MathLab/WaveRolle.lean), [rounding](MathLab/WaveLift.lean), [shape](MathLab/WaveShape.lean) | 8–11 |
| `three_powers`, `infinite_family`, `two_powers` | [Three powers](MathLab/WaveBlend.lean), [two powers](MathLab/WaveUnbounded.lean) | 12–13 |
| `twisted_roots`, `positive_roots`, `unique_power` | [Polynomials](MathLab/WavePade.lean), [distinguishing orders](MathLab/WaveDirection.lean), [interpolation](MathLab/CycleLines.lean), [joint independence](MathLab/WaveIndependent.lean) | 14–21 |
| `upper`, `affinely_independent`, `exact_criterion`, `maximum` | [Determinant](MathLab/WaveGram.lean), [geometry](MathLab/WaveGeometry.lean), [bound](MathLab/WaveLimits.lean) | 4, 22 |

The first eight proofs work directly. The [last seven](clients.txt) take OpenAI's discrepancy theorem as an argument. The combined check below supplies the existing proof to each of those seven implications. In particular this step is part of the proof of the obstruction. The constructions and counterexamples stand on their own.

## Credit and scope

* Bent Fuglede, [Orthogonal exponentials on the ball](https://doi.org/10.1016/S0723-0869%2801%2980005-0) (2001), for the original question on the size of orthogonal sets. It is distinct from the question about spectral sets and tiling.
* Gal Binyamini, Avner Kiro, Gady Kozma and Jonathan Pila, [Counting Bessel Zeros and Applications](https://arxiv.org/abs/2610.28477v1), section 8, Propositions 8.2 and 8.3. **They already proved the unweighted odd-dimensional implication from Schanuel's conjecture**, using fixed-order independence and the determinant argument with repeated distances. This note uses a Gram determinant. The directions developed here include varying orders jointly, arbitrary prescribed powers, approximation of shapes and the failure for mixtures.
* S. Fischler and T. Rivoal, [Zeros of E-functions and of exponential polynomials defined over the algebraic numbers](https://arxiv.org/abs/2503.20345v1), Theorem 1.9 and section 4, on related common zeros and divisibility. See the NIST Digital Library of Mathematical Functions for the [integral](https://dlmf.nist.gov/10.9#E4), [half-integer formulas](https://dlmf.nist.gov/10.49) and [recurrences](https://dlmf.nist.gov/10.51). The Lean statements use the integrals directly. Page 26 explains the Bessel notation.
* The suggestion to vary radial weights came from a prior AI-assisted discussion supplied by the account holder. The interpolation and coefficient arguments reuse the exponential-equations work in this collection. OpenAI Codex developed the proofs, note and examples at the account holder's request. These are research results offered for review. No historical priority, independent human review or endorsement is claimed.

## Test the example

The standard-library program [examples.py](examples.py) uses rational arithmetic with explicit Taylor remainder bounds. It certifies the six intervals on page 3 and checks positive definiteness for all 46,656 assignments by bounding principal minors. See the [results](checks/examples.txt). Run it with Python assertions enabled.

~~~bash
python3 examples.py
~~~

An optional [browser test](experiment/check.py) runs the diagram, the one-dimensional quadrature and the mixture calculator under Chromium at twelve viewport widths. It requires the Python Playwright package and Chromium. Run `python3 experiment/check.py experiment/Waves.html work/screens`. The [recorded run](checks/browser.txt) used floating-point arithmetic. The independent rational calculation only concerns the tetrahedron. Neither is used by Lean.

The sample intervals were located with [mpmath](https://mpmath.org/). DM Sans, Source Serif 4 and IBM Plex Mono are embedded with their notices in the offline experiment. See also the [dependency licenses](licenses/README.md). The [TeX source](Waves.tex) can be built with two passes of `pdflatex Waves.tex`.

## The arithmetic input

OpenAI's [Schanuel paper, Theorem 1.5](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L401) states that for every additive function f on ℂ there is a field derivation d over ℚ satisfying

    d(z) − d(exp z) / exp z = f(z)    for every complex z.

The exact [formal challenge](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/SchanuelDiscrepancies.lean#L25) and [solution](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L67) are pinned. The proof name is **OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq**.

## Independent checks

- All [41 local modules compiled](checks/build.txt) in a fresh output directory with pinned dependencies present. Each target printed the three ordinary axioms. [Lean's checker replayed all 41 modules](checks/replay.txt) on their imported dependencies. Two builds yielded the same [standalone export](checks/export.txt) digest. [Nanoda checked 52,265 declarations](checks/standalone.txt) including dependencies.
- The [published solution](https://math.mit.edu/~drew/schanuel/exports/SchanuelDiscrepancies.solution.ndjson.zst) comes from [Andrew Sutherland's site at MIT](https://math.mit.edu/~drew/schanuel/). The [original check](checks/original.txt) accepted 179,254 declarations. Its exact decompressed bytes form the prefix of the combined check.
- The [Rust merger](join/src/main.rs) reindexes the local export and checks shared declarations. It rejects any new axiom. It writes just the extension, here 3,365,808 bytes compressed. The final declarations in the [application report](checks/applications.txt) are named by adding **.applied** to each implication. Each has proof term C P for a theorem C of type D → B and the published proof P of D. Its type is B.
- [A separate Python check](compare.py) computed structural digests without the Rust merger's index maps. It matched all 50,219 local declaration records including 48,498 shared records. It checked every extra proof application, its conclusion and the absence of other records. See the [comparison report](checks/comparison.txt).
- The [combined check](checks/combined.txt) accepted **181,020 declarations**. [A second run](checks/rebuild.txt) repeated the export, merger, digests and combined kernel check using the supplied script. The [configuration](nanoda.json) treats any axiom outside propext, Classical.choice and Quot.sound as an error. Natural-number and string kernel extensions are enabled. Record counts and declaration counts differ because a format record can include a group of inductives, constructors and recursors.
- In the separate [negative control](checks/negative.txt) only the last conclusion was changed. The checker rejected the altered stream while the published and bundled files remained unchanged.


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

**rebuild** exports all 15 Lean results, compiles the Rust merger with its lockfile, regenerates the extension and checks the combined stream. The **build** mode stops after exporting the local results. The Python comparison reads the newly exported clients, the original file and the bundled extension. To compare the rebuilt extension explicitly, run **SUFFIX=work/rebuilt.ndjson.zst python3 compare.py**. It has the same required digest. The programs expect the exact inputs listed below. Run with Python assertions enabled.

## Byte-level record

All digests below refer to decompressed NDJSON, format 3.1.0.

| Part | SHA-256 |
| --- | --- |
| Published discrepancy solution | 20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54 |
| Standalone application export | 5d13ac0217598ea99262be0080c0387104255746d429d64b65efd4a2e671c8b1 |
| Appended extension alone | c9765a65fa3884b3286dc4dea9e6e0c23fb39b4629252630a5d2029b81c103f5 |

The merger uses structural keys and the comparison uses recursively hashed structures. Both identify de Bruijn expressions up to bound-variable renaming and binder annotations, following [Lean's expression equivalence](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Expr.lean#L805). The position of each bound occurrence, universe data, types and values are preserved. The comparison checks names, references, declaration data and proof contents. Nanoda supplies type checking.

## Scope of verification

The arithmetic proof is hosted externally. The combined check uses the original published export. Verification depends on the specified definitions, the proof export format, the kernel implementation and the three permitted axioms. The independent checker tests proof terms. The pictures, Taylor bounds, polar-coordinate simplification of the coefficient on page 13, Bessel-function translation and historical discussion are separate parts of the exposition.
