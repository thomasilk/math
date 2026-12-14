# When every reading is wrong

[Try the switches](experiment/Recover.html) offline or [read the illustrated note](When-every-reading-is-wrong.pdf). Five witnesses report three switches each. Every witness makes a mistake. There is still a unique best triple. Turn off switch 0 in reading 2 and three triples will tie. The example starts on page 1. Its algebraic version lets the hidden directions mix with one another and move as you measure them.

## Three results

1. **A decoder.** At a point that was already measured, a curve may have been forced to zero to cancel an error. Dividing by the vanishing factor recovers a direction. The formal derivative does this at the missing point. Together the direct and recovered directions span exactly the affordable space. The dimension is the same at every point. The spaces themselves can differ. See pages 8–16.
2. **A moving machine.** The inputs and outputs of a matrix form pairs. The pairs form a subspace, even when the matrix is singular. Suppose the correct matrix varies polynomially with degree at most h and you read it at N different points. Allow up to u wrong readings in any given column and v in any given row, counting whole columns and rows. If u + h + v < N, the correct graph can be recovered everywhere, even when some entry is wrong at every point. See pages 5–6 and 21–22.
3. **An exact price.** Give a model a cost for how much its directions move and for how many directions are missing in the reports. To insist on a particular answer at one point, count how many required directions are still unaffordable at each budget. Add those counts. The sum is the minimum possible total cost. At a damaged site, keep only individual witnesses in the desired space **before** combining them. See pages 23–42. Page 43 derives a counting formula for finite fields by hand.

I developed these problems while studying [OpenAI's paper on periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8516). These proofs use ordinary algebra over a field. No arithmetic theorem from the paper is required. Page 53 points to established work on polynomial interpolation. I make no priority claim.

## Read the mathematics in Lean

- [Questions.lean](Questions.lean) states ExactCost and PointMatters using only Mathlib. [Proof.lean](Proof.lean) connects both to the implementation and prints the axiom lists for [63 targets](targets.txt).
- [RecoverBase](MathLab/RecoverBase.lean), [RecoverJet](MathLab/RecoverJet.lean), [RecoverDual](MathLab/RecoverDual.lean) and [RecoverSpectrum](MathLab/RecoverSpectrum.lean) develop the two kinds of witnesses, complementary tests and dimensions. [RecoverFive](MathLab/RecoverFive.lean) and [RecoverSix](MathLab/RecoverSix.lean) treat the two examples. [RecoverMachine](MathLab/RecoverMachine.lean) and [RecoverTable](MathLab/RecoverTable.lean) give the general machine results.
- [RecoverMotion](MathLab/RecoverMotion.lean), [RecoverHeight](MathLab/RecoverHeight.lean), [RecoverLoss](MathLab/RecoverLoss.lean) and [RecoverOptimal](MathLab/RecoverOptimal.lean) study moving spaces. [RecoverEvery](MathLab/RecoverEvery.lean), [RecoverTies](MathLab/RecoverTies.lean), [RecoverForced](MathLab/RecoverForced.lean), [RecoverDichotomy](MathLab/RecoverDichotomy.lean) and [RecoverLimit](MathLab/RecoverLimit.lean) treat prescribed values, optimality and uniqueness. [RecoverTwo](MathLab/RecoverTwo.lean) computes the two-line example.


## Reproduce the checks

A [new Lake build](checks/build.txt) compiled 47 local modules using the pinned dependencies. A [local replay](checks/replay.txt) checked them with imported dependencies. [Two independent exports](checks/export.txt) had identical decompressed bytes by SHA-256. [Nanoda](checks/nanoda.txt) checked 19,495 declarations reachable from the 63 targets with propext, Classical.choice and Quot.sound as the only permitted axioms. This tests the formal arguments. Reviewing the definitions and the correspondence to the mathematical questions remains essential.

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

The second command tests rejection of a deliberately changed claim. The [source control](checks/negative-lean.txt) changes the price at the first point from two to one. The [export control](checks/negative-export.txt) changes the matching argument in the serialized statement. Both failed as expected. The serialized test requires this exact decompressed digest.

~~~
d9726e86b141b9b92a688923dfdef975b2d04cb44274606f8a378602b327cfbe
~~~

## Try the experiment

[engine.js](experiment/engine.js) implements a separate finite calculation. [check.py](experiment/check.py) compares it with direct linear algebra and exhaustive enumeration. The [arithmetic checks](checks/examples.txt) include 1,196 report arrays, 11,637 comparisons with block matrices and derivatives, 20,102 attained costs and 18,662 comparisons of the number of winning values with enumeration. Intersecting only after combining directions gave 1,941 strict underestimates in these tests. The optional [browser checks](checks/browser.txt) use Playwright for Python with Chromium.

~~~bash
bash check.sh examples
python3 experiment/browser_test.py
~~~

Use Python 3.11 and Node.js 18 or newer. [Directions.tex](Directions.tex) contains the text and diagrams. The PDF adds running heads, page numbers and bookmarks. The experiment contains its fonts and their licenses. No compiler, proof stream or compiled modules are bundled.

