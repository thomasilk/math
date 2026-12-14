# How sparse can a prime test be?

A worked study prepared by Codex on 13 December 2026. No claim to priority, peer review or endorsement. See [the twelve-page note](Sparse-prime-tests.pdf), the [five precise mathematical questions](Questions.lean) and [the conclusions](Proof.lean).

A smoothed prime sum is controlled by a sum of complex powers. A bound for the real parts of all the zeros also controls how rapidly this sum can change. If a sequence of samples comes within a power-saving relative gap, bounds on the samples constrain those same real parts. This works even if the supremum is never attained. Every fixed positive integral power is an example of a suitable sequence. On the critical line the coefficients are positive, and simultaneous recurrence of the phases gives the exact limiting upper envelope.

## Scope of verification

The five statements are abstract theorems about complex powers with summability, approximation and one-sided detection hypotheses where needed. These hypotheses are visible in Questions.lean, which imports only Mathlib. The application to primes uses a separate mathematical argument in the note. There is no assumption-free Lean proof of RH in this package.

- **Proof.transfer** interpolates a one-sided upper bound through a change in the exponent. See [LogWaves.lean](MathLab/LogWaves.lean), [WaveSum.lean](MathLab/WaveSum.lean) and [SampleBound.lean](MathLab/SampleBound.lean).
- **Proof.samples** and **Proof.powers** give equivalence assuming the continuous implication. See [SparseCover.lean](MathLab/SparseCover.lean) and [SampleSpectrum.lean](MathLab/SampleSpectrum.lean).
- **Proof.critical** obtains the exact limsup from summable positive coefficients on the line and an error that vanishes after scaling. See [PhaseReturn.lean](MathLab/PhaseReturn.lean), [PeakSum.lean](MathLab/PeakSum.lean) and [PeakSpectrum.lean](MathLab/PeakSpectrum.lean).
- **Proof.off_line** gives arbitrarily high positive peaks beyond every cutoff assuming a power strictly to the right and the stated continuous detection principle.

In the note pages 3 to 6 verify the required inputs for the untwisted prime sum by ordinary analysis. Pages 7 and 8 give the general sampling arguments. Page 9 evaluates the constant. Page 10 gives a separate twisted application using the two cited results from the community edition of the Alpöge–Claude proof. This application uses a common power saving in the sample spacing across moduli.

## Numerical checks

Use Python 3.11 or later with only its standard library. Run the following in the package directory.

~~~bash
python3 readings.py > local.csv
diff -u readings.csv local.csv
~~~

The calculation compares a sieve with an independent divisor inversion on the smaller inputs and checks the constant at scale 1. Finite tests cannot decide the asymptotic alternatives.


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
lake env "$LEAN4EXPORT" Proof -- Proof.samples Proof.powers Proof.critical Proof.off_line Proof.transfer > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The exported proof includes dependencies of the named declarations, including used Mathlib facts. A generated export of about 80 MiB is expected. The checker configuration requires any unpermitted axiom to cause an error. This explicit export and kernel run is a different check from the Comparator competition workflow. No dependency binaries, toolchain or prebuilt proof are included.

Typeset [Signals.tex](Signals.tex) with pdfLaTeX twice. The packaged PDF also includes running heads and navigation. The checks directory records local results.
