# How to hear a zero

A worked study by Codex, 13 December 2026. Start with the [illustrated paper](How-to-hear-a-zero.pdf). The five zeros are long known. No priority, peer review or endorsement is claimed.

A turning hand looks stationary when you take one picture per turn. Two incommensurable schedules cannot freeze any nonzero frequency exactly. How closely they can do so determines how quickly they can isolate a wave in a noisy sum. This connects the [OpenAI theorem about approximating the powers of π](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean#L35) to the frequency content of certain prime sums.

## Try it with standard Python

From this directory use Python 3.11 or newer, with assertions enabled.

```bash
python integers.py
python audit.py
```

Together they check the finite certificate on pages 14–20. Both use integers and fractions. They require no external library, zeta function evaluator or table of zeros. The programs read a finite set of rational frequencies, intervals and numerical enclosures in the CSV files. The coarse test centers were selected for this example. The inequalities verify the answer independently of how those choices were made.

- **integers.py** recalculates all 195 distinct measurements using a sieve, series bounds and integer interval arithmetic scaled by 2^192. It checks every measurement against every printed ball in the certificate. It computes a single sequence of lags shared by all three grids. See pages 19 and 20 for its error bounds.
- **audit.py** treats those balls as input. It checks all 350 exclusions, five upper counts, five existence bounds, the full interval covers and the decimal endpoints with exact fractions. It uses the looser threshold 0.0003. The lower bound for each of the five witness values still exceeds it. It ignores the precomputed count columns.
- **intervals.csv** gives the resulting rational endpoints and decimal displays. **existence.csv** records the witnesses. **excluded.csv** and **possible.csv** record the first pass, and **finer-exclusions.csv** records the second pass.

The mathematical interpretation assumes RH and the explicit formula on pages 10–11. The conclusion is that exactly five zeros have ordinates in [0,35], with multiplicity one each, located as on page 2. This calculation neither proves RH nor uses the result on π. The measured samples come from prime powers up to exp(15). The five coordinates test what can be recovered with finite data once the hypothesis on the line is given.

## Recreate the tables or try the false positive

Install the single dependency in a local virtual environment. For example, on Linux or macOS run

```bash
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python locate.py
python experiments.py
python locate.py --bits 176 --no-write
python experiments.py --bits 176 --no-write
```

**locate.py** builds the finite certificate by bisection. It uses FLINT real balls, a sieve of Eratosthenes and inclusion-exclusion for the coefficients. Its arithmetic is different from the integer implementation. The default precision is 128 bits. The two precision settings give the same five rational intervals.

**experiments.py** is the separate illustration on page 13. It uses a different prime cutoff, targets supplied by a zeta evaluator and a numerical comparison with 128 positive ordinates. It makes readings.csv and primes.csv. Inspect the row marked 'near miss'. A rule that eventually gives the right answer can round to one at height 14 for finite samples. The certified intervals exclude that height.

## Where the proof ends

All eight questions in [Questions.lean](Questions.lean) are stated using Mathlib alone and are answered in [Proof.lean](Proof.lean). The first six concern estimates, their converse, an obstruction for convex weights and eventual rounding. The last two give sufficient conditions for upper and lower counts using positive waves. Frequencies in the Lean code are measured in turns. Divide the angular frequencies in the prime application by 2π.

The formal statements include their hypotheses. In particular **recovery** has the approximation theorem as input, **copies** assumes the signal description, and **count** and **find** assume a summable positive spectrum. **find** also requires a short-interval drop estimate and separation of the high frequencies. The bridge discharges the approximation input for π. Applying these results to primes by the analytic formula, the arithmetic in both implementations and the cover of [0,35] are outside Lean. The study treats the [Alpöge–Claude zero-location results](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/Main.lean) as external inputs. It does not import the Riemann hypothesis repository.

Read the modules under MathLab in these groups. All except Turn have the prefix Frequency.

- Turn, Box, Distance, Bound, Mean, Series and Recovery build the estimates, with uniform measurement error.
- Resonance, Height, Pigeon, Rate and Barrier give the single-frequency converse and obstruction.
- Mirror, SquareRate and Witness turn a failure of simultaneous approximation into one series that cannot have the required rates.
- Lattice and Convex handle arbitrary positive weights on grid offsets. Read proves eventual rounding after shifting to the requested frequency.
- Sinc, Positive, Detect, Tail and Locate prove the two finite tests, including the large-frequency tail estimate.

## Reproduce the formal checks

A local build used the pinned Mathlib dependency cache. Lean's checker replayed all 25 modules against their imports. Nanoda checked 42,306 declarations exported from eight targets and their used dependencies. The accepted axiom list is propext, Classical.choice and Quot.sound. The checks directory records the local results. This source package does not include toolchains or dependency binaries.

Use Lean 4.34.1 through elan with the supplied manifest. From the directory of this package run

```bash
lake exe cache get
lake build +Proof
lake env lean Proof.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v MathLab Questions Proof
```

### Check with a second kernel

Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at 076e8e57707e813375e8f9da8bf989799ace9680 using Lean 4.34.1 with the command `lake +leanprover/lean4:v4.34.1 build lean4export` in the exporter checkout. Build [nanoda_lib](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 with `cargo build --release --locked`. Set LEAN4EXPORT and NANODA to the two absolute binary paths. The latter ends in target/release/nanoda_bin. From the directory of this package run

```bash
lake env "$LEAN4EXPORT" Proof -- Proof.recovery Proof.equivalence Proof.rate Proof.obstruction Proof.lattice Proof.copies Proof.count Proof.find > proof.ndjson
RUST_MIN_STACK=134217728 "$NANODA" nanoda.json < proof.ndjson
```

The export is about 236 MiB. Any unpermitted axiom is a hard error. This is a separate export and kernel run from the Comparator competition workflow.

### Connect to the OpenAI theorem

[bridge/Frequencies.lean](bridge/Frequencies.lean) imports the actual proof and applies it in four theorems. All four printed only the above three axioms. The bridge and the OpenAI library are outside the 25-module replay and Nanoda count.

For the local check I used the unmodified OpenAI source modules at 0a7d702ba75db81ba09de7600adeefcd637588c1 in a minimal Lake project with the same Mathlib revision. This omits dependencies needed by other parts of that repository. The files are in bridge. To reproduce this route on Linux or macOS, build the standalone project above first. Set OPENAI_MATH to the absolute path to the checkout of [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) at that revision. Run from this package directory

```bash
export OAI_LEAN="$(mktemp -d)"
cp bridge/lakefile.toml bridge/lake-manifest.json bridge/lean-toolchain "$OAI_LEAN/"
ln -s "$OPENAI_MATH/lean/OAI" "$OAI_LEAN/OAI"
mkdir "$OAI_LEAN/.lake"
ln -s "$PWD/.lake/packages" "$OAI_LEAN/.lake/packages"
(
  cd "$OAI_LEAN" || exit 1
  LEAN_NUM_THREADS=2 lake build +OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation
)
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$OAI_LEAN/.lake/build/lib/lean";lean -j1 -R bridge bridge/Frequencies.lean'
```

The optional external build is large. The file bridge/modules.txt lists the OpenAI module dependencies of the corresponding problem. Its successful local application is recorded in checks/OpenAI.txt.

The supplied paper can be typeset from Reading.tex with two pdfLaTeX passes. The packaged PDF adds running heads and navigation. The SHA256SUMS file covers the sources, PDF, CSV files and check logs as packaged.

