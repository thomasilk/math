# How many eigenvalues fit?

[Illustrated proof](Finite-spectra.pdf) · [Two interactive views](experiment/Poles.html) · [Exact definitions](Questions.lean) · [Lean proofs](Proof.lean)

Imagine an infinite row of numbers. A machine moves each one a place to the right, sometimes shrinking it. It also measures one number from the old row and uses it to scale a fixed row $x$ that it adds to the output.

**Can you choose $x$ to make some states double and others flip sign?** In [the example](experiment/Poles.html), ask for $2,2,-1$. The repeated 2 asks for a chain of length two. Multiply three factors.

$$
(1-2z)^2(1+z)=1-3z+4z^3.
$$

Put 1 at position 5 and read the coefficients backwards, including the missing zero. This gives $x=(0,0,4,0,-3,1,0,\ldots)$. It realizes exactly that list of nonzero eigenvalues. The original and changed rules now share exactly two nonzero proper closed invariant subspaces. They are the rows vanishing at the first position and the rows vanishing at the first two positions.

Try changing the signs. The two shared subspaces stay the same. Add a fourth entry and one disappears. The example uses a particular shift and measurement detailed on pages 2 and 27–33. The general theorems below explain which parts persist for other operators.

## Replacing a finite list

Fix a bounded quasinilpotent operator $T$ on a complex Banach space and a bounded linear measurement $\xi$. Quasinilpotent means that the spectral radius is zero. For a vector $x$, let $S_x w=Tw+\xi(w)x$. We keep $T$ and $\xi$ fixed.

Two vectors $x,v$ are in the same **family** if $v-x$ belongs to a finite-dimensional $S_x$-invariant subspace. This is an equivalence relation. Different families for the same $T,\xi$ can have different limits on the list length.

Assume $S_x$ has a finite list $L$ of nonzero eigenvalues. Lists are unordered and repetitions count. `lists` specifies the full nonzero spectrum and all generalized eigenspace dimensions. A value $b$ occurring $t$ times has $\dim\ker(S_x-bI)^q=\min(q,t)$ for every $q$. The empty list means no nonzero spectral points.

For a proposed list $M$ put $r=\max(0,|M|-|L|)$.

- **Always permissible.** Every list of the same length or shorter occurs in the family.
- **Longer lists.** For $r>0$ the replacement is possible exactly when some $u$ is killed by a power of $S_x$ and $\xi(S_x^{r-1}u)\ne0$.
- **All solutions.** If one solution is $v$, the others, including $v$ itself, are exactly $v+w$ where some power of $T$ kills $w$ and $\xi(T^j w)=0$ for every $j\ge0$.
- **If $T$ is injective**, the solution within the family is unique whenever it exists. For a longer list the first $r$ successive inclusions of kernels of powers of $S_x$, starting at $\ker I$, must all be strict. This condition suffices.
- **Common subspaces for injective $T$.** Shortening the list preserves every closed subspace invariant under both $T$ and $S_x$. Equal lengths give the same collection in both directions. The original operator alone may have many other invariant subspaces.

Zero feedback is allowed for the list results. The rank-one existence statements explicitly require rank exactly one. For each quasinilpotent $T$ on an infinite-dimensional complex Banach space, a rank-one change giving finite spectrum exists exactly when some rank-one change leaves the operator quasinilpotent. This reformulates the existence condition in [Adi Tcaciuc's two questions](https://arxiv.org/pdf/1805.03277v2#page=10). It also implies that every rank-one change of a counterexample to his first question produces infinitely many distinct nonzero eigenvalues.

## A trace test and a sharp example

Suppose $T$ is injective, $x,\xi$ are nonzero and $S_x$ has list $L$. If

$$
\liminf_{q\to\infty} q\lVert T^{2q}\rVert^{1/q}=0,\qquad \xi(x)=\sum_{b\in L}b,
$$

then one nonzero proper closed subspace in $\ker\xi$ works for $T$ and **every** $S_v$ using that measurement. For the empty list this gives a restricted case of Question 2. Pages 22–24 give a more general statement for an arbitrary positive integer $m$ in place of 2, using $m-1$ initial coefficient equalities.

The sharp examples on the continuous dual of $c_0$ have lower limit $e$ and meet the earlier coefficient conditions. For every $m\ge1$ and capacity $k\ge0$, one family realizes exactly the lists of lengths $n\le k$. For any such list the common nonzero proper closed subspaces number exactly $k-n$. At full capacity there is no such common subspace. The shift alone has invariant subspaces, so this does not answer Question 2 in general.

## Where the proofs live

| Topic | Main declarations in [Proof.lean](Proof.lean) | Pages |
| --- | --- | --- |
| Exact list, centers and families | `finite_lists`, `family_rule`, `readings`, `unique_start` | 5–6, 9–14 |
| Replacement and its cost | `replacement`, `shorter`, `all_choices`, `unique_choice`, `accounting` | 14–17 |
| Rank-one existence | `rank_one_test`, `same_measurement` | 8, 18 |
| Trace and square-zero constraint | `trace_difference`, `square_zero` | 19 |
| Shared subspaces | `orbit`, `preservation` | 20–21 |
| Occasional small powers | `exponential`, `common`, `trace_test` | 22–24 |
| Fixed Hilbert space and all capacities | `all_sizes` | 25–26 |
| Sharp examples, every list and exact count | `boundary` | 27–33 |

[Questions.lean](Questions.lean) imports Mathlib separately from the solution. [The TeX source](Poles.tex) contains the proofs in words. The printed proof includes an elementary Fourier argument for the degree bound and a direct limit comparison on page 28. The formal file proves the required lower-limit and exponential statements.

## Reproduction

Use an unprivileged directory with elan, git, Bash, GNU sha256sum and zstd. The project pins [Lean 4.34.1](https://github.com/leanprover/lean4/tree/v4.34.1) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Third-party tactics execute during builds.

~~~bash
sha256sum --quiet -c SHA256SUMS
lake exe cache get
bash check.sh build
bash check.sh replay
~~~

For the independent check, build [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) with `lake +leanprover/lean4:v4.34.1 build lean4export` and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929) with `cargo build --release --locked`, each in its own pinned checkout. Then in this directory run the following with the actual absolute paths.

~~~bash
export LEAN4EXPORT=/absolute/path/to/lean4export/.lake/build/bin/lean4export
export NANODA=/absolute/path/to/nanoda_lib/target/release/nanoda_bin
bash check.sh export
bash check.sh kernel
bash negative.sh
~~~

[All 20 targets](targets.txt) use only [the three listed axioms](checks/axioms.txt). See the [build](checks/build.txt), [104 replays](checks/replay.txt), [export digest](checks/export.sha256) and [independent kernel check](checks/nanoda.txt) of 54,646 declarations including dependencies. [The negative control](negative.sh) changes the additional length from $|M|-|L|$ to $|M|-|M|$ with the proof fixed. This would allow every length. [Lean](checks/negative-lean.txt) and [Nanoda](checks/negative-export.txt) reject the substitution. The control checks the exact digest first because it uses numeric references into that export.

The [optional example check](experiment/check.py) uses Python 3.11+, Playwright for Python and a locally installed Chromium executable named `chromium`. Run `python3 experiment/check.py` with assertions enabled to compare exact matrix ranks, elementary symmetric sums, and independent shift calculations against the example. [Results](checks/experiment.txt) also cover 15 screen widths.

## Sources and authorship

- [Adi Tcaciuc](https://arxiv.org/abs/1805.03277v2) introduced the questions and the scalar test used here. [J. Bračič, R. Drnovšek, M. Kandić, V. Müller and A. Peperko](https://arxiv.org/abs/2612.04103v2) studied stability and upper growth bounds. The measurement and shift examples draw on that line of work. This project reuses 51 Lean modules from the earlier delayed-feedback package.
- [Alfred Brauer](https://doi.org/10.1215/S0012-7094-52-01910-8) showed how to shift a matrix eigenvalue. See also [D. A. Bini and B. Meini](https://arxiv.org/abs/1512.07118v1). The rank-one determinant and the relation between orders of zeros and multiplicity are classical. See T. Kato, *Perturbation Theory for Linear Operators*, Chapter IV, §6, and [Marcel Hansmann, Proposition 3.2](https://arxiv.org/abs/2610.33630v1). [Behrndt, Leben, Martínez Pería and Trunk](https://arxiv.org/abs/1403.7758v2), Theorem 2.2, give general bounds on changes in Jordan chains.
- [Gurvits, Rodman and Spitkovsky](https://www.math.uh.edu/~hjm/v017n4/0501GURVITS.pdf), Theorem 3.1, treat spectral assignment for fixed Hilbert space operators under a finite stabilization assumption. [Dobosevych and Hryniv](https://arxiv.org/abs/2007.08841v1) treat a fixed self-adjoint operator with discrete spectrum. [Hansmann](https://arxiv.org/abs/2610.33630v1), Theorem 1.3, can prescribe the perturbation while choosing the background operator. Pages 34–35 compare scopes and credit earlier proposals about the first question.
- [Dependency sources and licenses](licenses/README.md) identify the software used. Font licenses are embedded in the demonstration.

OpenAI Codex prepared the proofs, code and exposition for an independent study in December 2026. The replacement test, common-subspace rule and sharp examples are the results developed here. No historical priority, independent human review or endorsement is claimed.
