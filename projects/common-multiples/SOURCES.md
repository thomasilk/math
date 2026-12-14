# Sources and scope

This package is a worked application motivated by recent work on the Riemann hypothesis. The design of the integer product and the follow-up arguments carry no claim of historical priority. This directory contains no files taken from a recent claimed solution of RH.

## External Lean material

- Jonas Whidden, [Robin1984, a Lean formalization of Robin's 1984 criterion](https://github.com/kimihiro64/Robin1984/tree/5d462e9160c92b76c0bcf28f85fe7715b7024acc), 30 November 2026. See its [source map](https://github.com/kimihiro64/Robin1984/blob/5d462e9160c92b76c0bcf28f85fe7715b7024acc/formalization.yaml) and [citation](provenance/Robin1984/CITATION.cff). The forward argument uses the weighted prime error bound and the bound on the zero sum from NicolasLandau. The converse uses the positive Mellin measure and the Landau continuation argument from GRH, together with the real-axis and logarithmic derivative lemmas. We use 18 files from this project. The statements called GRH inside these support modules do not import a proof of RH.
- Alex Kontorovich, Terence Tao and contributors, [Prime Number Theorem and More](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), 2024–. See the [citation](provenance/PrimeNumberTheoremAnd/CITATION.cff). The 65 selected files come from [the fork used for the Robin formalization](https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/f8f58c749d6cde8a641348fcd5e4702993651cd6). [Chebyshev.lean](https://github.com/kimihiro64/PrimeNumberTheoremAnd/blob/f8f58c749d6cde8a641348fcd5e4702993651cd6/PrimeNumberTheoremAnd/IEANTN/Chebyshev.lean) is also a mathematical reference for LCM/Factorial.lean, Thirty.lean and Chebyshev.lean. These files implement the lower bound with their own constants.
- [Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and the [Mathlib community library](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). See [NumberTheory/Chebyshev.lean](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Chebyshev.lean) for the bridge between log L and the prime sum. The exact revisions of external Lake packages are in lake-manifest.json.

### Accounting for the port

The supplied copies retain their source notices. The upstream [Robin1984 license](provenance/Robin1984/LICENSE), [licensing notes](provenance/Robin1984/LICENSING.md) and [PNT license](provenance/PrimeNumberTheoremAnd/LICENSE) are included. Both projects use Apache-2.0. The whole source package is distributed under [Apache-2.0](LICENSE), subject to the upstream notices.

The [source index](provenance/source-index.csv) lists every selected file, its pinned permalink and its SHA-256 digest before and after the port. Both source projects target Lean 4.33.1. Of 83 dependencies, 77 are byte-identical to their sources. Each of the six modified files has a notice at the top. The [complete patch](provenance/port.patch) includes the following changes.

- In the fork's HadamardLogDerivative file, switch one import to Mathlib's Nonvanishing module and use the renamed function logarithmic derivative lemmas. CanonicalProduct uses the renamed lemma too.
- In CartanBound make an inequality premise explicit. In CartanProductBound and GammaStirlingAux use the updated nonnegative product comparison lemma.
- In Robin1984's MGFAnalyticContinuation file remove an obsolete proof step.

The patch has been applied from scratch to a fresh copy of the selected upstream sources and all resulting hashes checked. The bundled files already include it. There are no changes to the Mathlib checkout.

## Mathematical references

- Guy Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothèse de Riemann*, Journal de Mathématiques Pures et Appliquées (9) 63 (1984), 187–213, MR0774171. See Lemma 2 in particular.
- Jean-Louis Nicolas, [Petites valeurs de la fonction d'Euler](https://doi.org/10.1016/0022-314X(83)90055-0), Journal of Number Theory 17 (1983), 375–388. Edmund Landau, [Über einen Satz von Tschebyschef](https://eudml.org/doc/158244), Mathematische Annalen 61 (1905), 527–550.
- For another elementary criterion see Jeffrey C. Lagarias, [An elementary problem equivalent to the Riemann hypothesis](https://doi.org/10.1080/00029890.2002.11919883), American Mathematical Monthly 109 (2002), 534–543.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, chapters 4, 10 and 11. NIST Digital Library of Mathematical Functions, [§25.2](https://dlmf.nist.gov/25.2), [§25.4](https://dlmf.nist.gov/25.4) and [§25.10](https://dlmf.nist.gov/25.10). Masatoshi Suzuki, [On variants of Chebyshev's conjecture](https://arxiv.org/abs/2411.07436v3).
- Levent Alpöge, [announcement and original file links](https://alpo.ge/remark.pdf). See the community edition's [prime remainder](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/Zeros/PrimeError.lean) and [zero criterion](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/Zeros/Criterion.lean). OpenAI's [extended Riemann hypothesis release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) and [formal target configuration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.json) provide a second point of comparison. The present criterion uses a single ordinary prime sum.
- The independent comparison of numerical frequencies uses [FLINT](https://flintlib.org/) through [python-flint](https://python-flint.readthedocs.io/). The five leading peaks are selected before that comparison.

