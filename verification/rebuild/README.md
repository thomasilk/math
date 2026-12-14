# Fresh builds

[Statement index](../statements/README.md) · [Reproduction guide](../../VERIFICATION.md) · [Proof targets](../projects.json)

These transcripts record additional runs of `python3 verify.py kernel PROJECT` in separate copies of the release sources. Each started with an empty project build directory. The pinned external dependency cache, including Mathlib, was reused. The script imported the final module, checked the axiom lists, replayed the local files, exported the named proofs and ran Nanoda. Each transcript ends with file integrity checks and the script’s exit message. Timing lines from the shell and trailing spaces are omitted. Build warnings from dependencies are retained.

Counts include dependencies. A check of an implication keeps its hypotheses. The last column records [additional checks](../../VERIFICATION.md#supplying-the-discrepancy-theorem) using the supplied discrepancy proof, where applicable.

| Project | Local replay | Declarations checked | Published input supplied |
| --- | ---: | ---: | ---: |
| [finite-spectra](finite-spectra.txt) | 104 | 54,646 |  |
| [delayed-feedback](delayed-feedback.txt) | 63 | 51,834 |  |
| [lower-limit](lower-limit.txt) | 22 | 51,454 |  |
| [rank-one](rank-one.txt) | 22 | 58,588 |  |
| [few-translates](few-translates.txt) | 34 | 35,705 |  |
| [sharp-translates](sharp-translates.txt) | 75 | 40,163 |  |
| [common-multiples](common-multiples.txt) | 109 | 65,879 |  |
| [cosine-window](cosine-window.txt) | 18 | 44,674 |  |
| [fourth-powers](fourth-powers.txt) | 10 | 28,368 |  |
| [sparse-samples](sparse-samples.txt) | 10 | 19,094 |  |
| [frequency-recovery](frequency-recovery.txt) | 25 | 42,306 |  |
| [signed-prime-errors](signed-prime-errors.txt) | 10 | 28,599 |  |
| [weighted-waves](weighted-waves.txt) | 41 | 52,265 | [181,020](quick-weighted-waves.txt) |
| [overlap](overlap.txt) | 68 | 35,378 | [179,740](quick-overlap.txt) |
| [log-digits](log-digits.txt) | 102 | 31,810 | [180,436](quick-log-digits.txt) |
| [exponential-relations](exponential-relations.txt) | 153 | 34,914 | [180,845](quick-exponential-relations.txt) |
| [message-in-two](message-in-two.txt) | 78 | 16,994 |  |
| [partial-views](partial-views.txt) | 51 | 20,465 |  |
| [damaged-readings](damaged-readings.txt) | 47 | 19,495 |  |
