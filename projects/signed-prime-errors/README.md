# When a prime error changes sign

[Read the twelve-page note](When-a-prime-error-changes-sign.pdf). This is an application of the Dirichlet zero theorem in the Alpöge–Claude project to a concrete pair of parameters from the proof. The note contains a derivation and a numerical certificate, with no claim of historical priority.

## Three different kinds of evidence

* The zero-location hypothesis is a special case of the [community project](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/Main.lean). The signed explicit formula is proved in ordinary mathematics on pages 4–5.
* [Questions.lean](Questions.lean) isolates the four formal conclusions. [Proof.lean](Proof.lean) proves them from Mathlib. The block lemma and the concavity test are general. The signed wave representation and the indicated numerical inequalities are hypotheses of the specializations. No local axiom asserts them.
* [certificate.py](certificate.py) supplies those numerical checks with ball arithmetic, using [constants.py](constants.py) and [sieve.py](sieve.py). It computes the centering constant from Dirichlet data at 1. It checks all 6,651 intervals and two specific witnesses. Checks at the central point are additional evidence and are unnecessary for the argument. FLINT and the Python implementation are trusted numerical inputs outside Lean.

## Reproduce the numerical run

Use Python 3.12 and an isolated environment. The two logs are [audit.txt](checks/audit.txt) and [cross.txt](checks/cross.txt). The second changes the precision, Taylor length and cutoff. Run these commands in the package directory.

~~~bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python certificate.py --audit --central
python certificate.py --central --bits 176 --terms 26 --cut 16
~~~

Both runs check the decimal enclosure for c and all decisive inequalities. The first also compares four entries with direct d-term sums at each of 1 and 1/2, plus derivatives at 1. It checks the integer witnesses using SymPy and an explicit set of quadratic residues. All bounds are strict. A failure raises an exception. To reproduce the illustrative plot data use python chart.py. The chart uses ordinary floating point only for the illustration.

## What verification established

The clean build and replay covered ten modules. The independent kernel run checked 28,599 exported declarations, permitting only the three standard axioms. This does not constitute a formalized proof of the explicit formula, a verification of the Python checks in Lean, or an independent recheck of the community project.

## Build and independent checks

Use an unprivileged directory with a standard Lean installation managed by elan, git, and network access to the pinned dependencies. Third-party tactics run at build time. Lean 4.34.1 is selected by lean-toolchain. The manifest pins Mathlib to d13f23b723b8a846827a245b89c10fc7d3f11612.


```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Questions Proof
```

The four printed results should list only propext, Classical.choice and Quot.sound. The last command checks the 10 modules of this package against their imported dependencies. The Mathlib cache is an input to this replay.

### Independent kernel check

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1. In that checkout use `lake +leanprover/lean4:v4.34.1 build lean4export` with elan. The v4.34.0 exporter tag is used with the patch toolchain because there is no corresponding exporter tag for 4.34.1. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. The latter binary is target/release/nanoda_bin. From the directory of this package, set LEAN4EXPORT and NANODA to the two absolute binary paths, then run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.blocks Proof.certify Proof.signs Proof.binary > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of about 148 MiB is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Bias.tex](Bias.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
