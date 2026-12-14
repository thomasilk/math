# What can a measurement hide?

[Start with the illustrated notes](What-can-a-measurement-hide.pdf) or open the [experiment](experiment/Measure.html) offline. In the middle panel use five positions and one bit per pair per position. Each reader can see at most 32 reports. The possible messages number **164**. The first four pages show how they fit. See pages 12–15 for one proof of optimality and 16–22 for a second proof that works for arbitrary limits.

## Three questions

1. **Three partial views.** A message is a triple. How many messages fit if AB, AC and BC each have a cap on the number of distinct pairs? Repeated pairs can be counted in layers. This reduces the exact answer to at most n + p trials of integer arithmetic, where n and p are the number of possible B and C values. This counts trials. Their bit cost can grow. Frohmader's [Flag f-vectors of three-colored complexes](https://arxiv.org/abs/1006.4689v1) treats the related general extremal problem. I make no priority claim.
2. **Many partial views.** Suppose there is a way to combine any two letters so that knowing either input and the output determines the other input. Every reader must respect that same combination through a similar rule on the reader's reports. At any length and with any nonnegative information limits, nested sets of independent choices come within less than one whole letter of the best asymptotic count on a logarithmic scale when the alphabet has at least two letters. That allowance is sharp. The six-cell example explains why mere symmetry does not suffice.
3. **An arithmetic motivation.** In [OpenAI's period paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L1924), several measurements of the same object can jointly control its size. Pages 5–11 follow how the proof gets the common starting object. [InfoTransfer](MathLab/InfoTransfer.lean) formalizes only the numerical implications of its stated premises. The extra measurement on page 11 requires additional hypotheses. The coding theorems are independent of that arithmetic paper. See also [OpenAI's formal scope note](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#L24).

## Find a proof

- [Questions](Questions.lean) defines the code bound and its sharpness directly in terms of finite sets and functions. [Proof](Proof.lean) connects those definitions to the development and lists checks for [51 targets](targets.txt).
- [InfoThirtyTwo](MathLab/InfoThirtyTwo.lean) treats the 164 example directly. [InfoTracks](MathLab/InfoTracks.lean) and [InfoRectangles](MathLab/InfoRectangles.lean) give the reduction to nested rectangles. [InfoPivot](MathLab/InfoPivot.lean), [InfoPayments](MathLab/InfoPayments.lean), [InfoAllocate](MathLab/InfoAllocate.lean) and [InfoFill](MathLab/InfoFill.lean) reduce the search. In [InfoFast](MathLab/InfoFast.lean), Pairs.greatest states that the answer is attained and is an upper bound. It allows zero budgets and empty alphabets. [InfoPairTests](MathLab/InfoPairTests.lean) evaluates two examples.
- [InfoLatin](MathLab/InfoLatin.lean) defines the cancellation rule. [InfoBlocks](MathLab/InfoBlocks.lean), [InfoThin](MathLab/InfoThin.lean), [InfoStrict](MathLab/InfoStrict.lean), [InfoPrices](MathLab/InfoPrices.lean) and [InfoNormal](MathLab/InfoNormal.lean) describe the best sets. [InfoFunctional](MathLab/InfoFunctional.lean) gives a sum of products inequality.
- [InfoCapacity](MathLab/InfoCapacity.lean), [InfoMix](MathLab/InfoMix.lean), [InfoOneLetter](MathLab/InfoOneLetter.lean) and [InfoSharp](MathLab/InfoSharp.lean) connect information limits to counts at each length. [InfoCorner](MathLab/InfoCorner.lean) and [InfoSix](MathLab/InfoSix.lean) give counterexamples without the common operation. The handwritten note includes additional calculations, such as the golden ratio on page 48.

## Reproduce the checks

A [new Lake build](checks/build.txt) compiled 51 local modules using the pinned dependencies. A [local replay](checks/replay.txt) checked them with imported dependencies. [Two independent exports](checks/export.txt) had identical decompressed bytes by SHA-256. [Nanoda](checks/nanoda.txt) checked 20,465 declarations reachable from the 51 targets with propext, Classical.choice and Quot.sound as the only permitted axioms. This tests the formal arguments. Reviewing the definitions and the correspondence to the mathematical questions remains essential.

Use Bash, elan and Lean 4.34.1. See the [versions and licenses](licenses/README.md). Start in the extracted folder. The cache download needs network access on first use.

~~~bash
sha256sum -c --quiet SHA256SUMS
lake exe cache get
bash check.sh lean
~~~

For an independent check, build [lean4export 076e8e57](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) using Lean 4.34.1 and [Nanoda 0da9f98f](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with Cargo in release mode. Install zstd. Set the variables to absolute paths.

~~~bash
export LEAN4EXPORT=/path/to/lean4export
export NANODA=/path/to/nanoda_bin
bash check.sh export
bash negative.sh
~~~

The second command tests rejection of a deliberately changed claim. The [source control](checks/negative-lean.txt) asks for cardinality two where the original proof gives one. The [export control](checks/negative-export.txt) changes the matching argument in the serialized statement. Both failed as expected. The serialized test requires this exact decompressed digest.

~~~
ce5ba3521249c88f0d573a5e2888d5dc986e6fd468eac77faad52c6c6c2dc1d2
~~~

## Try the experiment

[engine.js](experiment/engine.js) implements the finite computations separately from Lean. Python 3.10+ and Node.js 18+ suffice to rerun the [arithmetic tests](checks/examples.txt). They include all 187,500 settings of the size and budget controls, 471,774 block endpoints, comparisons to a slower exact search on 5,727 instances and enumeration of every subset of six small boxes. The optional [browser tests](checks/browser.txt) use Playwright for Python and Chromium on the path.

~~~bash
bash check.sh examples
python3 experiment/browser_test.py
~~~

[Signals.tex](Signals.tex) is the source of the note. The final PDF adds running heads, page numbers and bookmarks. The experiment includes its fonts and their licenses. No compiler, dependency cache, compiled modules or proof stream is bundled.

