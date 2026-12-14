# Four applications to powers of π

The [sampling project](../../projects/frequency-recovery/) defines a condition called `Good` on the step sizes used to measure a wave. Its eight ordinary targets do not assume any fact about π without stating the hypothesis.

An additional [Lean file](../../projects/frequency-recovery/bridge/Frequencies.lean) applies [OpenAI’s simultaneous approximation theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/PiApproximation.lean#L35). It verifies that the powers of π satisfy the condition, derives the recovery and rate statements and applies the rounding rule under its stated signal hypotheses.

[Lean output](build.txt) · [Nanoda output](kernel.txt). The separate kernel run accepted 134,781 declarations. It leaves the signal hypotheses in the fourth theorem intact.

## Repeat the additional check

Use the [tool versions](../../VERIFICATION.md) and follow the [project’s optional build instructions](../../projects/frequency-recovery/README.md) to build the unmodified OpenAI modules in `OAI_LEAN` and the sampling project itself. Remain in the project directory. Keep `LEAN4EXPORT`, `NANODA` and `OAI_LEAN` set to absolute paths. Then run

```bash
set -euo pipefail
export LEAN_NUM_THREADS=1 RUST_MIN_STACK=134217728
mkdir -p work/pi
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$PWD/work/pi:$LEAN_PATH:$OAI_LEAN/.lake/build/lib/lean"
  lean -j1 -R bridge -o work/pi/Frequencies.olean bridge/Frequencies.lean
  "$LEAN4EXPORT" Frequencies -- \
    MathLab.Frequencies.pi_good MathLab.Frequencies.pi_recovery \
    MathLab.Frequencies.pi_rate MathLab.Frequencies.pi_copies |
    "$NANODA" nanoda.json
'
```
