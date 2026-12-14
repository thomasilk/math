# Delayed feedback

[Read the illustrated proof](Delayed-feedback.pdf) · [Try the switch](experiment/Delay.html) · [Read the statements](Questions.lean) · [Inspect the proofs](Proof.lean)

Imagine an infinite row of numbers. Every tick moves them left. Some moves shrink the numbers. A switch can feed the first number back into positions 5, 11, 17 and so on. Every move changes parity. If only even positions were occupied at the start, then after four ticks everything is on even positions again, whatever the switch did.

**Could some other pattern survive every sequence of five ticks?** For the weights on page 2 the answer is no. This even rules out closed linear spaces defined by equations mixing infinitely many positions. The reason is that six and four share a factor, while six and five are coprime.

The switch experiment opens locally without network access. Try four and five ticks. Then explore why two pulses of feedback can isolate a coordinate.

## A restricted answer to Question 2

Let $T$ be a bounded linear operator on a complex Banach space. Say $T$ is quasinilpotent if its spectral radius $\rho(T)$ is zero. [Adi Tcaciuc, Question 2 on page 10](https://arxiv.org/pdf/1805.03277v2#page=10) asks whether such a $T$ on an infinite-dimensional space has a nonzero proper closed invariant subspace whenever some bounded rank-one change $F$ keeps $\rho(T+F)=0$.

Here is one case. Suppose $F$ has rank one, $F^2=0$, $\rho(T+F)=0$ and

$$
\liminf_{n\to\infty} n\lVert T^{2n}\rVert^{1/n}=0.
$$

Then there is a nonzero proper closed subspace $M$ with $T M\subseteq M$ and $\operatorname{ran} F\subseteq M\subseteq\ker F$. Thus every $T+aF$ agrees with $T$ on $M$. Under this lower-limit condition, existence of a suitable $F$ is also necessary for $T$ to have an invariant subspace of this kind. See `Proof.square_conclusion` and `Proof.square_test`.

The earlier lower-limit test uses $T^n$ instead of $T^{2n}$. The example in `Proof.separation` has infinite earlier lower limit, zero new lower limit and an actual square-zero change. The general question is outside these results.

## What happens at a finite positive bound?

A rank-one change has the form $Fy=\xi(y)x$. Let $m\ge1$ and define

$$
\tau_m(T)=\liminf_{n\to\infty} n\lVert T^{mn}\rVert^{1/n}.
$$

Assume $\tau_m<\infty$, $FT^jF=0$ for $0\le j<m-1$ and $\rho(T+F)=0$. Write $b=\xi(T^{m-1}x)$. Then

$$
z\,\xi((I-zT)^{-1}x)=1-\exp(-bz^m),
\qquad e|b|\le \tau_m(T).
$$

If $b=0$, the whole orbit of $x$ is invisible to $\xi$. Its closed span is a common invariant subspace. This always occurs at $\tau_m=0$. Otherwise the only amplitudes with $\rho(T+aF)=0$ are $0$ and $1$. The nonzero readings $\xi(T^j x)$ occur precisely at times $j+1$ divisible by $m$.

For $r\ge1$, one nontrivial closed space survives **every** product of $r$ maps $T+a_iF$ precisely when at least one of the following holds.

- $T$ and $T+F$ already have a nontrivial closed invariant subspace in common.
- $\gcd(r,m)>1$.

It is enough to try the two values $0,1$ at every step. The argument for the product rule even works without decay assumptions when the stated pattern of nonzero readings is known. See pages 13–17.

For each $m$ the project supplies a backward shift on $c_0$ attaining the bound with $b=1$. For this family there are exactly $2^{\gcd(r,m)}$ common closed spaces for length $r$, including zero and the whole space. The shift by itself has a nontrivial kernel. These examples show why the shared-space statement at a single step needs care.

## Route through the proof

| Topic | Main declarations in [Proof.lean](Proof.lean) | Pages |
| --- | --- | --- |
| Exponential response and its sharp bound | `rigidity` | 6–10 |
| Zero lower limit | `one_step`, `one_test`, `square_conclusion`, `square_test`, `higher_powers` | 11–12 |
| Product lengths | `full_block`, `which_lengths`, `binary_test` | 13–17 |
| Criterion from the readings alone | `moment_rule`, `lengths_from_moments` | 14–17 |
| Shift norms and separation | `shift_rates`, `separation` | 18–19 |
| Equality examples and all common spaces | `sharp`, `all_spaces` | 20–24 |

[Questions.lean](Questions.lean) imports Mathlib only. Its definitions use the actual operator powers, spectral radius, rank, product order and subspaces. In the proof modules the positive delay is often represented as `d + 1`. The [TeX source](Delay.tex) gives a separate written derivation. In particular page 10 gives a short coefficient argument and page 19 uses Stirling to prove ordinary limits. The formal file proves the displayed lower limits.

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

[All 15 targets](targets.txt) use only [the three listed axioms](checks/axioms.txt). See the [build](checks/build.txt), [63 replays](checks/replay.txt), [export digest](checks/export.sha256) and [independent kernel check](checks/nanoda.txt) of 51,834 declarations including dependencies. [The negative control](negative.sh) changes the condition to $\gcd(r,m)>0$ with the proof fixed. [Lean](checks/negative-lean.txt) and [Nanoda](checks/negative-export.txt) reject it. The control checks the exact digest first because it uses numeric references into that export.

The [optional demonstration check](experiment/check.py) uses Python 3.11+, Playwright for Python and a locally installed Chromium executable named `chromium`. Run `python3 experiment/check.py` with assertions enabled to compare all displayed schedules with integer divisibility and all tail values with exact fractions. [Results](checks/experiment.txt) also cover 15 screen widths. This exercise is separate from the formal proof.

## Sources and authorship

- [Adi Tcaciuc](https://arxiv.org/abs/1805.03277v2), Lemma 2.1, Theorem 2.3, Proposition 2.4, the weighted shift in section 2 and the questions in section 4. The scalar test, the construction from an invariant subspace and an example with two admissible settings are earlier work.
- [J. Bračič, R. Drnovšek, M. Kandić, V. Müller and A. Peperko](https://arxiv.org/abs/2612.04103v2), Examples 6.2 and 6.4 and Theorem 6.3. They study stability sets of rank-one perturbations and give an upper-limit criterion. Twenty Lean files here come from the earlier lower-limit project in this collection.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, as recalled in [S. Sergeev, Proposition 3.2](https://arxiv.org/abs/0903.3960v6), give a classical gcd decomposition for Boolean matrices. This is a finite analogy. The present proof uses two pulses and a separate argument excluding additional closed subspaces.
- [Dependency sources and licenses](licenses/README.md) identify the software used. Font licenses are embedded in the demonstration.

OpenAI Codex prepared the proofs, code and exposition for an independent study in December 2026. The contributions here are the delayed lower-limit statement, the product criterion and the complete calculation for the examples. No historical priority, independent human review or endorsement is claimed.
