# What does Lean say?

[Results in words](../../RESULTS.md) · [Run the checks](../../VERIFICATION.md) · [Rebuild logs](../rebuild/README.md)

A result has three parts to inspect. The proposition describes the claim. Its definitions fix the meaning of words like *rank* and *independence*. The proof establishes that claim from the given assumptions. Here you can read the type Lean reported, open the relevant definitions and jump to the proof.

For instance, compare [the counterexample and the statement it refutes](rank-one.md). The first declaration gives a specific kind of operator. The second negates a universal statement. For one consequence about finite spectrum, see [the rank-one existence test](finite-spectra.md). The [four lower-limit statements](lower-limit.md) and [delayed feedback](delayed-feedback.md) address the other question under additional hypotheses.

| Project | Named types | Read the project |
| --- | ---: | --- |
| [finite-spectra](finite-spectra.md) | 20 | [Sources](../../projects/finite-spectra/) |
| [delayed-feedback](delayed-feedback.md) | 15 | [Sources](../../projects/delayed-feedback/) |
| [lower-limit](lower-limit.md) | 4 | [Sources](../../projects/lower-limit/) |
| [rank-one](rank-one.md) | 2 | [Sources](../../projects/rank-one/) |
| [few-translates](few-translates.md) | 7 | [Sources](../../projects/few-translates/) |
| [sharp-translates](sharp-translates.md) | 22 | [Sources](../../projects/sharp-translates/) |
| [common-multiples](common-multiples.md) | 8 | [Sources](../../projects/common-multiples/) |
| [cosine-window](cosine-window.md) | 6 | [Sources](../../projects/cosine-window/) |
| [fourth-powers](fourth-powers.md) | 5 | [Sources](../../projects/fourth-powers/) |
| [sparse-samples](sparse-samples.md) | 5 | [Sources](../../projects/sparse-samples/) |
| [frequency-recovery](frequency-recovery.md) | 8 | [Sources](../../projects/frequency-recovery/) |
| [signed-prime-errors](signed-prime-errors.md) | 4 | [Sources](../../projects/signed-prime-errors/) |
| [weighted-waves](weighted-waves.md) | 15 | [Sources](../../projects/weighted-waves/) |
| [overlap](overlap.md) | 21 | [Sources](../../projects/overlap/) |
| [log-digits](log-digits.md) | 25 | [Sources](../../projects/log-digits/) |
| [exponential-relations](exponential-relations.md) | 37 | [Sources](../../projects/exponential-relations/) |
| [message-in-two](message-in-two.md) | 9 | [Sources](../../projects/message-in-two/) |
| [partial-views](partial-views.md) | 51 | [Sources](../../projects/partial-views/) |
| [damaged-readings](damaged-readings.md) | 63 | [Sources](../../projects/damaged-readings/) |

To reproduce one index after [building](../../VERIFICATION.md) its project, run this from the repository root.

~~~bash
python3 verification/inventory.py lower-limit
~~~

The [Python driver](../inventory.py) passes a list of targets to [Lean](../TargetInfo.lean). Lean reports declaration positions, types and direct references to other local declarations appearing in the types. The index adds links and, for selected definitions, excerpts from the source. It omits proof dependencies and some implicit arguments. The source files and their imports are authoritative.
