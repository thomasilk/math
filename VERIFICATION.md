# Reproducing a proof

[Home](README.md) · [Results and assumptions](RESULTS.md) · [Credits and versions](CREDITS.md)

**Start with the claim.** In [the rank-one example](projects/rank-one/Question.lean), read `universal` and `counterexample` before [the proof](projects/rank-one/Proof.lean). In particular, verify that rank means dimension **exactly one** and the statement quantifies over every bounded operator of that rank. A checker cannot decide whether this matches the question you meant to ask.

## Read or rerun a check

The [statement index](verification/statements/) links each theorem to its source. Its types come from running Lean on the built projects. The [fresh build transcripts](verification/rebuild/) cover every project, starting each time with an empty local build directory and reusing a pinned external dependency cache. For the four projects with a published input, the additional runs also verified the combined proof using the recorded digest of that input. The table links to the first checks where available and the fresh build for the standalone exponential-relations check.

## What the counts mean

A target is a named declaration selected for checking. It may be a supporting lemma or one part of a larger theorem. Several declarations can express different versions of the same result. Modules are source files replayed against their imported dependencies. Nanoda counts all declarations in a proof export, including dependencies. Shared dependencies occur repeatedly. None of these counts measures the number of new mathematical discoveries.

| Project | Targets | Modules | Nanoda | With published input |
| --- | ---: | ---: | ---: | ---: |
| [finite-spectra](projects/finite-spectra/) | [20](projects/finite-spectra/Proof.lean) | [104](projects/finite-spectra/checks/replay.txt) | [54,646](projects/finite-spectra/checks/nanoda.txt) |  |
| [delayed-feedback](projects/delayed-feedback/) | [15](projects/delayed-feedback/Proof.lean) | [63](projects/delayed-feedback/checks/replay.txt) | [51,834](projects/delayed-feedback/checks/nanoda.txt) |  |
| [lower-limit](projects/lower-limit/) | [4](projects/lower-limit/Proof.lean) | [22](projects/lower-limit/checks/replay.txt) | [51,454](projects/lower-limit/checks/nanoda.txt) |  |
| [rank-one](projects/rank-one/) | [2](projects/rank-one/Proof.lean) | [22](projects/rank-one/checks/replay.txt) | [58,588](projects/rank-one/checks/nanoda.txt) |  |
| [few-translates](projects/few-translates/) | [7](projects/few-translates/Proof.lean) | [34](projects/few-translates/checks/replay.txt) | [35,705](projects/few-translates/checks/nanoda.txt) |  |
| [sharp-translates](projects/sharp-translates/) | [22](projects/sharp-translates/Proof.lean) | [75](projects/sharp-translates/checks/replay.txt) | [40,163](projects/sharp-translates/checks/nanoda.txt) |  |
| [common-multiples](projects/common-multiples/) | [8](projects/common-multiples/Proof.lean) | [109](projects/common-multiples/checks/replay.txt) | [65,879](projects/common-multiples/checks/nanoda.txt) |  |
| [cosine-window](projects/cosine-window/) | [6](projects/cosine-window/Proof.lean) | [18](projects/cosine-window/checks/replay.txt) | [44,674](projects/cosine-window/checks/nanoda.txt) |  |
| [fourth-powers](projects/fourth-powers/) | [5](projects/fourth-powers/Proof.lean) | [10](projects/fourth-powers/checks/replay.txt) | [28,368](projects/fourth-powers/checks/nanoda.txt) |  |
| [sparse-samples](projects/sparse-samples/) | [5](projects/sparse-samples/Proof.lean) | [10](projects/sparse-samples/checks/replay.txt) | [19,094](projects/sparse-samples/checks/nanoda.txt) |  |
| [frequency-recovery](projects/frequency-recovery/) | [8](projects/frequency-recovery/Proof.lean) | [25](projects/frequency-recovery/checks/replay.txt) | [42,306](projects/frequency-recovery/checks/nanoda.txt) |  |
| [signed-prime-errors](projects/signed-prime-errors/) | [4](projects/signed-prime-errors/Proof.lean) | [10](projects/signed-prime-errors/checks/replay.txt) | [28,599](projects/signed-prime-errors/checks/nanoda.txt) |  |
| [weighted-waves](projects/weighted-waves/) | [15](projects/weighted-waves/Proof.lean) | [41](projects/weighted-waves/checks/replay.txt) | [52,265](projects/weighted-waves/checks/standalone.txt) | [181,020](projects/weighted-waves/checks/combined.txt) |
| [overlap](projects/overlap/) | [21](projects/overlap/Proof.lean) | [68](projects/overlap/checks/replay.txt) | [35,378](projects/overlap/checks/standalone.txt) | [179,740](projects/overlap/checks/combined.txt) |
| [log-digits](projects/log-digits/) | [25](projects/log-digits/Proof.lean) | [102](projects/log-digits/checks/replay.txt) | [31,810](projects/log-digits/checks/standalone.txt) | [180,436](projects/log-digits/checks/combined.txt) |
| [exponential-relations](projects/exponential-relations/) | [37](projects/exponential-relations/Clients.lean) | [153](projects/exponential-relations/checks/replay.txt) | [34,914](verification/rebuild/exponential-relations.txt) | [180,845](projects/exponential-relations/checks/combined.txt) |
| [message-in-two](projects/message-in-two/) | [9](projects/message-in-two/Proof.lean) | [78](projects/message-in-two/checks/replay.txt) | [16,994](projects/message-in-two/checks/nanoda.txt) |  |
| [partial-views](projects/partial-views/) | [51](projects/partial-views/Proof.lean) | [51](projects/partial-views/checks/replay.txt) | [20,465](projects/partial-views/checks/nanoda.txt) |  |
| [damaged-readings](projects/damaged-readings/) | [63](projects/damaged-readings/Proof.lean) | [47](projects/damaged-readings/checks/replay.txt) | [19,495](projects/damaged-readings/checks/nanoda.txt) |  |

The [machine-readable list](verification/projects.json) records the exact names, module groups and digest of each project’s file manifest. The [four extra applications to powers of π](verification/pi-application/) have their own check. The table excludes those four.

## Three local checks

Use a fresh checkout, Python 3.11 or later and, for proof builds, standard Lean tooling through [elan](https://github.com/leanprover/elan). Work in an unprivileged environment. Lake builds run third-party code. Each project has its own `lean-toolchain` and `lake-manifest.json`. All use Lean 4.34.1 with Mathlib at [d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Do not combine source directories into a single Lake project. They intentionally reuse module names.

**1. Check file integrity.** This offline command checks all recorded project digests, the listed checks and the axiom policy. It does not type-check proofs. The manifests help identify accidental changes. They are stored in the repository itself, so pin a trusted commit if authenticity matters.

```bash
python3 verify.py files
```

**2. Rebuild and replay one project.** The first run may download several GB of dependencies. Use the project name from the table. The `--cache` flag runs `lake exe cache get` for that project. Omit it if you already have the dependency cache.

```bash
python3 verify.py lean lower-limit --cache
```

The script builds the entry module, imports it into a separate Lean session, checks the axiom list of each target and replays the local modules through `leanchecker`. For manual checks, see each project’s README. The files named Questions or Question are designed for inspecting the statement apart from the implementation. For the consolidated exponential project, inspect [Clients.lean](projects/exponential-relations/Clients.lean) and its definitions.

**3. Recheck proof terms with another kernel.** Build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) at revision `076e8e57707e813375e8f9da8bf989799ace9680` with `lake +leanprover/lean4:v4.34.1 build lean4export`. Build [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) at revision `0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` with `cargo build --release --locked`. Use absolute paths.

```bash
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
python3 verify.py kernel lower-limit
```

This repeats step 2 and passes the exported proof to Nanoda. Every `nanoda.json` in the projects makes extra axioms a hard error. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A placeholder such as `sorryAx` is outside this set. Nanoda has its own implementation, but still relies on the meaning of the encoded terms and its implementation of Lean’s foundational rules.

## Supplying the discrepancy theorem

[Waves](projects/weighted-waves/), [overlap](projects/overlap/), [log digits](projects/log-digits/) and [exponential relations](projects/exponential-relations/) use [OpenAI’s derivation discrepancy theorem](CREDITS.md#exponentials-and-logarithms). Some of their Lean results start with that theorem as a hypothesis. Ordinary `kernel` mode checks those implications. The additional check applies each of them to an actual proof of the required input. Of the targets listed above, 7, 19, 19 and 37 respectively use this application step.

For a quick check, set `NANODA` as above and install Bash 4+, curl, zstd and GNU sha256sum. The script downloads the original solution export hosted by [Andrew Sutherland](https://math.mit.edu/~drew/schanuel/), checks its uncompressed SHA-256, adds the bundled extension after checking its digest and sends the combined stream to Nanoda. The download is about 265 MB compressed. This mode does not build the local source.

```bash
(cd projects/overlap && bash check.sh quick)
```

To regenerate the extension as well, use both tools, a current Rust toolchain, and the same project dependencies as before. This mode builds the project, checks the local export against its digest, rebuilds the merger with locked dependencies, verifies the regenerated extension digest and checks the combined proof. Follow the individual README for an additional structural comparison in Python.

```bash
python3 verify.py linked overlap --cache
```

The [wave comparison](projects/weighted-waves/checks/comparison.txt), [overlap comparison](projects/overlap/checks/comparison.txt), [log digit comparison](projects/log-digits/checks/comparison.txt) and [exponential relations comparison](projects/exponential-relations/checks/comparison.txt) record which local proof was applied and the resulting conclusion. These rely on the cited proof, its digest, the comparison programs and the independent checker. The OpenAI proof is supplied externally.

## What could still go wrong?

- A formal statement can differ from the prose, omit a condition or ask a weaker question. Read the statements, especially the domains, quantifiers and definitions of independence, error and rank.
- Arithmetic checks, pictures and supplementary paper arguments have separate evidence. A successful build says nothing about an extra claim in a caption.
- A proof can already exist elsewhere. The [source map](CREDITS.md) records precedents and reused material. The checks do not assign priority.
- Tool bugs are possible. Negative controls deliberately change a result to test that the checkers notice. See the [Lean](projects/damaged-readings/checks/negative-lean.txt) and [export](projects/damaged-readings/checks/negative-export.txt) rejections in the recovery example. For a second test, [change the limiting constant](projects/sharp-translates/negative.sh) from 77/4 to 75/4. Both [Lean](projects/sharp-translates/checks/negative-lean.txt) and [Nanoda](projects/sharp-translates/checks/negative-export.txt) reject it. In a third test, [change the last conclusion](projects/weighted-waves/negative.py) of the combined wave proof, keeping the proof term. [Nanoda rejects the change](projects/weighted-waves/checks/negative.txt). In [the block criterion](projects/delayed-feedback/negative.sh) weakening the condition from $\gcd(r,m)>1$ to $\gcd(r,m)>0$ also fails in [Lean](projects/delayed-feedback/checks/negative-lean.txt) and [Nanoda](projects/delayed-feedback/checks/negative-export.txt). These are expected failures on altered copies.
