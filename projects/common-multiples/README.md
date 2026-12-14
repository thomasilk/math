# A test made of common multiples

Take an integer n. Divide its cube by n, n+1, …, 2n and discard the fractional parts. For each quotient q find the smallest positive integer divisible by every integer from 1 to q. Call this L(q), with L(0) = 1. Multiply the n+1 answers to get P(n).

> Is P(n) larger than 2 to the power n³ for every n from 4 onward?

This is equivalent to the Riemann hypothesis (RH). Even requiring the comparison only for all sufficiently large n gives exactly the same condition. The first three comparisons all fail strictly.

## What to open

- [The 30-page paper](A-test-made-of-common-multiples.pdf) explains the idea on pages 1–5, follows the verified proof on pages 6–15 and develops further consequences on pages 16–27. Pages 28–30 document computation, verification and sources.
- [Questions.lean](Questions.lean) gives the statements using Mathlib alone. [Proof.lean](Proof.lean) proves them from the files in [LCM](LCM). No result of Alpöge, OpenAI or Anthropic is assumed or imported.
- [SOURCES.md](SOURCES.md) identifies the external Lean dependencies, their authors and the six compatibility changes.
- [Arithmetic.md](Arithmetic.md) gives the numerical error and overflow analysis. The tables and plots are separate from the proof.

The project proves equivalences and implications. A proof of one side of an equivalence is still needed to assert the other side. The reconstruction and analytic continuation on pages 16–27 are mathematical arguments on paper. The finite spectrum estimates are numerical illustrations.

## What Lean checked

| Declaration | What it says |
| --- | --- |
| Proof.every | RH iff all integer comparisons succeed for n ≥ 4 |
| Proof.eventually | RH iff all sufficiently late comparisons succeed |
| Proof.cutoff | Strict failure for n = 1, 2, 3 |
| Proof.tail_all | Eventual success implies success for all n ≥ 4 and conversely |
| Proof.separation | RH iff P(n)⁶ exceeds 2 raised to 6n³ + n² for all n ≥ 5 |
| Proof.sharp | RH iff the normalized lead (log₂ P(n) − n³)/n² has its unique minimum on n ≥ 4 at 4 |
| Proof.swings | Failure of RH iff the normalized lead eventually exceeds any chosen bound in both signs along subsequences |
| LCM.oscillate | A zero with real part above r ≥ 1/2 forces excursions of both signs beyond every fixed multiple of n^(2r−1) in the normalized lead |

The comparison at n = 4 gives a lead of about 0.1581487842 bits per n². At n ≥ 5 the proved conditional margin is strictly greater than 1/6. Both conditions above are formulated entirely with integer products, comparisons and powers.

### Follow the dependencies

1. `Boxes` compares a row of samples of a decreasing function with its integral. The extra endpoint will pay for the error.
2. `Substitution`, `Scale`, `Weights` and `Means` convert a weighted estimate by Robin into an upper bound for that error under RH.
3. `Endpoint`, `Finite` and `Forward` finish the direct proof. `Factorial`, `Thirty`, `Chebyshev` and `Margin` give a sharper lower bound and identify the exact minimizer. Small comparisons go through Lean's kernel.
4. `Transfer`, `Grid` and `Rate` move a bound from the squares to all real arguments. `PsiTransform` through `Landau` convert a one-sided bound into a zero-free region. `Reflect` and `Strip` supply complex analytic facts. `Swings` returns to integer comparisons.

## Reproduce the formal checks

Use [elan](https://github.com/leanprover/elan), git and an internet connection for the pinned Lean and Mathlib packages. The first build can use several GB. Work in a fresh unpacked copy on a 64-bit system. The first line is an optional integrity check using GNU coreutils.

```bash
sha256sum --quiet -c SHA256SUMS
lake exe cache get
LEAN_NUM_THREADS=2 lake --no-ansi build
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v PrimeNumberTheoremAnd Robin1984 LCM Questions Proof
```

Lean 4.34.1 and Mathlib v4.34.1 were used. A clean project build compiled 109 Lean files against prebuilt dependencies. Its 41 warnings belong to the imported projects. A separate Lean replay rechecked all 109 modules on their imported dependencies. The eight axiom inspections printed just `propext`, `Classical.choice` and `Quot.sound`. See [checks/build.txt](checks/build.txt) and [checks/replay.txt](checks/replay.txt).

### Optional second kernel

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using `lake +leanprover/lean4:v4.34.1 build lean4export`. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. Set LEAN4EXPORT and NANODA to the two absolute binary paths. The latter ends in target/release/nanoda_bin. From the project root run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.every Proof.eventually Proof.cutoff Proof.tail_all Proof.separation Proof.sharp Proof.swings LCM.oscillate > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The export was about 468 MiB. The Rust kernel checked 65,879 declarations without an error, rejecting any axiom outside the three listed above. See [the configuration](nanoda.json) and [the recorded result](checks/nanoda.txt). The check covers the exported declarations and their dependencies. Correctness of the statement as an interpretation of the mathematics is a separate human check.

## Rebuild the computations and figures

Run the following from the package root in a disposable copy. The scripts rebuild several CSV and TeX files. Use GCC or Clang on a platform with 128-bit integer support and Python 3.11 or later. The optional cross-check uses NumPy with extended precision long double, as on x86-64 Linux. The direct calculation in exact.py uses only Python's standard library.

```bash
g++ -std=c++17 -Wall -Wextra -Wshadow -O3 staircase.cpp -o staircase
./staircase 32768 > regenerated.csv
cmp regenerated.csv staircase.csv
g++ -std=c++17 -Wall -Wextra -Wshadow -O2 -fsanitize=undefined -fno-sanitize-recover=all staircase.cpp -o verify
./verify 32768 > verified.csv
cmp verified.csv staircase.csv
python3 exact.py
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python cross.py
OPENBLAS_NUM_THREADS=1 python spectrum.py
python compare.py
python figures.py
pdflatex -halt-on-error Staircase.tex
pdflatex -halt-on-error Staircase.tex
```

The integer table encodes closed intervals in units of 10⁻¹⁰ in natural logs. Both C++ runs agreed byte for byte. The independent multiplication check goes through 64 and the alternate prime multiplicity method checks 30 values, up to 32768. The frequency scan reads only the integer table. The comparison program separately computes reference zero heights with FLINT. Floating point tables may differ in their last digits across platforms. The packaged PDF adds running heads and navigation to the pdfLaTeX output.

Sources and logs are included. Compiled dependencies, the large proof export and binary executables are omitted.

