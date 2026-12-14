# What a translate can reach

[Illustrated proof](What-a-translate-can-reach.pdf) · [Offline experiment](experiment/Reach.html) · [Questions in Lean](Questions.lean) · [Answers in Lean](Proof.lean)

Imagine five buttons, numbered one through five. There is a lamp for each of the ten pairs of numbers. A button lights the four pairs containing its number. Two presses can light **seven** lamps. They share exactly one.

Now add one private lamp for each button. The wiring was tested with all fifteen lamps connected. You are allowed to use only the pair lamps. How much does that restriction cost? Counting the overlap of the private lamps separately makes a real difference. The example on pages 1–4 shows why the old estimate gives fewer than nine effective directions where ten are guaranteed.

## Main result

The [formal hypotheses](Questions.lean#L43) concern finite-dimensional complex inner product spaces. A source of dimension $n>0$ maps by $B$ into a space with a target projection $P$ of rank $D>0$. A finite group acts by unitary maps $\rho_g$ commuting with $P$. The allowed inputs form a subspace $R$. Given $0<c\le a\le1$ and $m\ge a^2$, assume the following.

1. For every input subspace $U$ with orthogonal projector $\Pi_U$, the squared Hilbert–Schmidt norm of $PB\Pi_U$ is at least $\dim U-(1-a)n$.
2. The codimension of $R$ is at most $(a-c)n$.
3. The average squared Hilbert–Schmidt norm of $B^*\rho_g B$ is at most $mn^2/D$.

A move contributes the subspace $P\rho_g B(R)$. Coverage is the dimension of the sum of the chosen subspaces divided by $D$. Let $p=n/D$ and let $r$ be the **smallest positive root** of

$$
r(1-r)(m-a^2)=(c-ar)^2.
$$

**Fixed count.** With at most $t$ moves, the exact worst-case guarantee is

$$
z\left[1-\left(1-\frac{cp}{z}\right)^t\right],\qquad z=\max(r,cp).
$$

For every feasible rational $p>0$ with $ap\le1$ and every larger proposed guarantee, the [sharpness theorem](Questions.lean#L121) gives a finite cyclic system at **that same ratio** where every allowed selection falls short. The dimensions themselves can vary. A particular finite instance may do better.

**Fixed price.** Now allow all input ratios. Each move costs $n$, including forbidden inputs, and the total budget is $LD$ with $L\ge0$. Set $h=Lc/r$. If $La<1$, the guarantee is zero. Otherwise the [exact guarantee](Questions.lean#L126) is as follows.

| Range | Guaranteed fraction |
| --- | --- |
| $1\le h\le3/2$ | $Lc/2$ |
| $3/2<h<2$ | Minimum of $r[1-(1-h/(t+1))^t]$ over integers from 1 through $\lceil h/(2-h)-1\rceil$ |
| $h\ge2$ | $r(1-e^{-h})$ |

The [neighbor test](Questions.lean#L189) gives a binary search for the first minimum. For example, at $a=c=m=1$ and $L=9/5$, the minimum is at five moves and the answer is $1-(7/10)^5=0.83193$. The smooth estimate would promise too much. See pages 20–21.

## Application and scope

The estimates motivating this problem are the [near-isometry](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L260), [second moment](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Spanning/SecondMoment/SpanningTheorem.lean#L295) and [input restriction](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/ShortAndEnough.lean#L339) in the community edition of the shorter Riemann proof.

Take $b\ge2$, $a=1-5/b^4$, $c=a-b^{-8}$ and $m=1+9/b^4$. At $L_0=\log(1+2b^2)$ the exact worst missed fraction is $1/(2b^2)+(75/4+o(1))/b^4$. At $2L_0$ it is at most $77/(4b^4)$, with sharp limiting coefficient $77/4$. The [formal barriers](Questions.lean#L179) defeat any smaller coefficient at every sufficiently large real $b$.

Sharpness refers to the abstract class above. The motivating arithmetic spaces have additional structure. The comparison on page 17 is a written identification of variables. This project imports Mathlib and does not change the Riemann hypothesis or improve its critical exponent.

## Proof map

| Question | Where to look |
| --- | --- |
| Why keep both measurements? | [Trace comparison](MathLab/FrameDual.lean), [effective dimension](MathLab/FrameRetain.lean), pages 7–9 |
| How can noncommuting subspaces be sampled? | [Trace inequality](MathLab/FrameCompression.lean) and [selection](MathLab/FrameChoice.lean), pages 10–11 |
| Are the worst cases actual unitary actions? | [Two blocks](MathLab/FrameTwoBlocks.lean), [cyclic realization](MathLab/FrameRealize.lean), [flat endpoint](MathLab/FrameFlat.lean), pages 12–14 |
| Where does rounding change the answer? | [Price intervals](MathLab/FrameBudgetCells.lean), [cutoff](MathLab/FramePriceCut.lean), [minimum](MathLab/FrameCellMinimum.lean), pages 15–16 and 20–21 |
| Why do the coefficients differ by half? | [Uniform bounds](MathLab/FrameRateLoss.lean) and [limits](MathLab/FrameGapLimit.lean), pages 18–19 |

## Reproduce the checks

Use Lean 4.34.1 with the [pinned packages](lake-manifest.json). The argument reuses 24 source modules from the earlier study in this collection, *How many translated spaces suffice?* The target list includes supporting results. There are 22 named declarations, 75 local modules and 40,163 declarations in the proof export including dependencies.

~~~bash
sha256sum -c SHA256SUMS
python3 experiments.py
lake exe cache get
bash check.sh build
bash check.sh replay
~~~

For an additional kernel, set `LEAN4EXPORT` and `NANODA` to absolute paths to [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) and [nanoda_bin](https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929). Use Bash 4+, zstd and GNU sha256sum.

~~~bash
bash check.sh export
bash check.sh kernel
bash negative.sh
~~~

Compare [axioms](checks/axioms.txt), [module replay](checks/replay.txt), [uncompressed export SHA-256](checks/export.sha256) and [Nanoda](checks/nanoda.txt). The negative test requires exactly the recorded serialization. It changes the double-budget answer from $77/4$ to $75/4$ while retaining the proof. [Lean](checks/negative-lean.txt) and [Nanoda](checks/negative-export.txt) both rejected the altered copies. The [example script](experiments.py) and [its output](checks/examples.txt) illustrate the ideas separately. Download the HTML to use the three experiments locally.

## Credit and status

OpenAI Codex developed the proofs, source and explanatory material during a study requested by the repository owner. [Levent Alpöge with Claude](https://alpo.ge/remark.pdf), [the shorter proof](https://math.mit.edu/~drew/shortgrh/), the readable edition from Anthropic and the [community project](https://github.com/leanprover-community/riemann-hypothesis/tree/6286ac8609d92973a2d35a9afb83bdc22e6fbe86) supply the motivating problem. Page 23 credits earlier related methods by Welch, Wolsey, Nemhauser, Fisher, Tropp, Bollobás, Janson and Riordan. Thanks to the authors of Lean, Mathlib and the independent checking tools. The offline experiment embeds its font licenses. This note is for review. No historical priority, independent human peer review or endorsement is claimed.

The [LaTeX source](Exact.tex) builds with two runs of `pdflatex Exact.tex`.
