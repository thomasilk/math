# Results and their limits

[Home](README.md) · [Formal statements](verification/statements/) · [Run the checks](VERIFICATION.md) · [Source credits](CREDITS.md)

Each heading links to a runnable project. The [statement index](verification/statements/) shows each claim as Lean reports it and links to the definitions and proof. A formal implication covers exactly the hypotheses printed in the source. The paper proofs explain why the ideas work and sometimes explore further consequences. Only the listed [targets](verification/projects.json) are counted in the release checks.

## Operators and small changes

### [How many eigenvalues fit?](projects/finite-spectra/)

Take a bounded quasinilpotent operator $T$ on a complex Banach space, fix a bounded scalar measurement $\xi$, and choose a vector $x$. Write $S_x w=Tw+\xi(w)x$. Keep changes $v-x$ inside some finite-dimensional subspace invariant under $S_x$. This defines the family of $x$.

Suppose $S_x$ has a finite list $L$ of nonzero eigenvalues, counting multiplicities. Every list of length at most $|L|$ occurs in the same family. Adding $r>0$ extra entries is possible exactly when some vector $u$ is eventually killed by $S_x$ and $\xi(S_x^{r-1}u)\ne0$.

For injective $T$ the vector for each feasible list in the family is unique. Equal lengths give the same closed subspaces shared with $T$. Shortening a list can add shared subspaces. In [one explicit family](projects/finite-spectra/Finite-spectra.pdf#page=27) any list of $n\le k$ entries leaves exactly $k-n$ shared nonzero proper closed subspaces.

For every quasinilpotent $T$ on an infinite-dimensional complex Banach space, some rank-one change gives finite spectrum exactly when some rank-one change keeps spectral radius zero. This reformulates the existence condition in Tcaciuc’s questions. A separate [trace test](projects/finite-spectra/Finite-spectra.pdf#page=24) forces a common subspace under a small-power hypothesis.

[Illustrated proof](projects/finite-spectra/Finite-spectra.pdf) · [Fill five slots](projects/finite-spectra/experiment/Poles.html) · [Definitions](projects/finite-spectra/Questions.lean) · [Twenty conclusions](projects/finite-spectra/Proof.lean)

### [Delayed feedback](projects/delayed-feedback/)

Suppose a rank-one change $Fy=\xi(y)x$ has $F^2=0$ and $T+F$ is quasinilpotent. If $\liminf_n n\lVert T^{2n}\rVert^{1/n}=0$, one nonzero proper closed subspace works for $T$ and every $T+aF$. The [explicit separation](projects/delayed-feedback/MathLab/DelayWitness.lean) has infinite lower limit for the original sequence with $T^n$. This answers [Tcaciuc’s Question 2](https://arxiv.org/pdf/1805.03277v2#page=10) under additional assumptions.

For positive integers $m$, assume instead $FT^jF=0$ whenever $0\le j<m-1$ and $\tau_m=\liminf_n n\lVert T^{mn}\rVert^{1/n}<\infty$. Retain the rank and quasinilpotence hypotheses. The response is $1-\exp(-bz^m)$ with $b=\xi(T^{m-1}x)$ and $e|b|\le \tau_m$. If the two operators have no common nontrivial closed invariant subspace, a nontrivial closed one survives **all** products of $r\ge1$ maps $T+a_iF$ exactly when $\gcd(r,m)>1$.

For every $m$, the bound is attained by a shift on $c_0$ with exactly $2^{\gcd(r,m)}$ shared closed spaces for length $r$, including zero and the whole space. The shift alone has an invariant subspace. This distinction matters for the unrestricted question.

[Illustrated proof](projects/delayed-feedback/Delayed-feedback.pdf) · [Try four and five ticks](projects/delayed-feedback/experiment/Delay.html) · [Definitions](projects/delayed-feedback/Questions.lean) · [Fifteen conclusions](projects/delayed-feedback/Proof.lean)

### [A lower-limit criterion](projects/lower-limit/)

Apply an operator $T$ repeatedly and record $b_n=n\lVert T^n\rVert^{1/n}$. What happens if the readings occasionally dip very low, even as the peaks grow without bound?

Set $\tau=\liminf b_n$. For bounded operators on a complex Banach space, $\tau<\infty$ forces spectral radius zero. If

$$
f(z)=z\xi((I-zT)^{-1}x)
$$

takes a value $c$ at only finitely many points, including none, then $f-c=P(z)\exp(az)$ for a nonzero polynomial $P$, with $e|a|\le\tau$. A single small power controls a whole disk through a finite geometric sum. A block of coefficients bounds the exponential factor. This replaces the **upper** limit in [Bračič, Drnovšek, Kandić, Müller and Peperko, Theorem 6.3](https://arxiv.org/abs/2612.04103v2) with the **lower** limit.

In particular, when $\tau=0$, a rank-one addition that keeps the spectral radius zero on an infinite-dimensional space forces the original operator to have a nontrivial closed invariant subspace. This is [Tcaciuc’s Question 2](https://arxiv.org/pdf/1805.03277v2#page=10) with an extra assumption. The general question is outside this conclusion.

[Four formal statements](projects/lower-limit/Questions.lean) · [Proof and examples](projects/lower-limit/Lower-limit-criterion.pdf) · [Lean conclusions](projects/lower-limit/Proof.lean). The weighted-shift endpoint examples on pages 6–7 are written arguments.

### [A counterexample on ℓ²](projects/rank-one/)

A rank-one feedback channel takes one scalar reading and sends it back in a fixed direction. There is a bounded operator on complex $\ell^2$, of norm at most one and spectral radius zero, with no nonzero proper closed invariant subspace, for which **every** bounded rank-one addition creates infinitely many distinct nonzero eigenvalues.

This verifies a negative answer to [Tcaciuc’s Question 1](https://arxiv.org/pdf/1805.03277v2#page=10). Earlier proposals exist on [ℓ¹](https://proofsandpeople.org/project/P000033) and [ℓ²](https://github.com/DialecTics123/isp-hilbert-perturbations/blob/c12851993b4244e3f140ba475de5dc9800805415/paper.tex#L59-L65). The contribution here is a formalized route using selected powers of a modified Anthropic construction. The two questions have different hypotheses.

[Standalone question](projects/rank-one/Question.lean) · [Five-page proof](projects/rank-one/Rank-one-perturbations.pdf) · [Exact negation](projects/rank-one/Proof.lean)

## Dimensions, arithmetic and test functions

### [The exact cost of choosing moved copies](projects/sharp-translates/)

Imagine a button for each number from one to five. A button lights the pairs containing its number. Two presses light seven pairs. What if the lamps are independent directions in a vector space, and the moves can rotate those directions into each other?

A finite group acts by unitary maps preserving a target of dimension $D$. Under [three bounds](projects/sharp-translates/Questions.lean#L43) on strength, unavailable inputs and mean squared overlap, let $p=n/D$ be the input ratio. Write $r$ for the [smaller positive root](projects/sharp-translates/Questions.lean#L29) of $r(1-r)(m-a^2)=(c-ar)^2$ and $z=\max(r,cp)$. With at most $t$ moves the exact worst fraction guaranteed is

$$
z\left[1-\left(1-\frac{cp}{z}\right)^t\right].
$$

For every larger proposed guarantee, [finite cyclic examples](projects/sharp-translates/Questions.lean#L66) defeat it at exactly the same ratio. When we charge per input dimension and allow the ratio to vary, a [finite test](projects/sharp-translates/Questions.lean#L189) handles budgets where the last whole move matters.

Keeping the two original error estimates separate in the selection problem below gives a further result. At budget $2D\log(1+2b^2)$ and $b\ge2$, at most a fraction $77/(4b^4)$ need be missed. The coefficient is asymptotically best under the three bounds. Sharpness in this abstract class leaves open what is possible in the particular arithmetic spaces that motivated it.

[Illustrated proof](projects/sharp-translates/What-a-translate-can-reach.pdf) · [Formal conclusions](projects/sharp-translates/Proof.lean) · [Offline experiment](projects/sharp-translates/experiment/Reach.html) · [Exact sample calculations](projects/sharp-translates/experiments.py)

### [How many moved copies fill a space?](projects/few-translates/)

Imagine using several imperfect views to recover the directions of a space of dimension $D$. A near-isometry estimate prevents the loss of too many directions. An average overlap estimate prevents the different views from repeatedly finding only the same ones. Both tolerances are $1/(8b^2)$, with $b\ge 2$. At most a fraction $b^{-8}$ of the source dimensions may be forbidden.

Under the [full hypotheses](projects/few-translates/Questions.lean#L79), a total input dimension at most $D\log(1+2b^2)$, charging even the forbidden dimensions, suffices to miss at most $7D/(8b^2)$ target dimensions. For this class of finite unitary actions, any smaller fixed loss coefficient fails for arbitrarily large $b$ at this budget. Reducing the budget by a fixed factor below one defeats every fixed loss coefficient.

[Proof, examples and comparison on p. 15](projects/few-translates/How-many-translates.pdf) · [Lean conclusions](projects/few-translates/Proof.lean). The comparison with the [shorter Riemann argument](https://github.com/leanprover-community/riemann-hypothesis/blob/6286ac8609d92973a2d35a9afb83bdc22e6fbe86/src/New/Reduction/ShortAndEnough.lean#L339) is on paper. Its arithmetic input has additional structure. These optimality results apply to the stated abstract class.

### [A test using only common multiples](projects/common-multiples/)

Let $L(q)$ be the least common multiple of the integers from 1 to $q$, with $L(0)=1$. Set

$$
P(n)=\prod_{j=n}^{2n} L\!\left(\left\lfloor n^3/j\right\rfloor\right).
$$

For example $n=4$ uses the five arguments $16,12,10,9,8$. The Riemann hypothesis is equivalent to $P(n)>2^{n^3}$ for every integer $n\ge4$. Requiring only eventual success gives the same condition. The comparisons at 1, 2 and 3 all fail. Taking logs converts the least common multiples to a sum over prime powers. The converse detects how a zero off the line would make the margins swing.

[Integer statements](projects/common-multiples/Questions.lean) · [Proof](projects/common-multiples/A-test-made-of-common-multiples.pdf) · [Dependencies and ports](projects/common-multiples/SOURCES.md). This is an equivalence. No proof of the required infinite family of inequalities is claimed here.

### [The cost of moving away from a cosine](projects/cosine-window/)

The classical cosine optimizer is credited to Montgomery and Taylor. This project measures how much the score deteriorates when the test shape changes. It obtains sharp quadratic stability estimates, equality cases, and a transition at $k=\pi$ with $k=\sqrt{2}w$. Above the transition a nonnegative optimizer can slide inside the interval. Signed competitors of fixed mass can drive the cost arbitrarily far down.

[Statements](projects/cosine-window/Questions.lean) · [Proof](projects/cosine-window/Why-a-cosine-wins.pdf) · [Link to the earlier formal definition](projects/cosine-window/Cosine.lean). No increase in a proportion of simple zeros follows here.

## Sampling and reconstruction

All four results below specify a class of signals. The analytic passage from particular primes to those signals and any numerical certificates require the separate arguments in the notes.

| Project | What is proved | Where the hypotheses matter |
| --- | --- | --- |
| [Fourth powers](projects/fourth-powers/) | A bound at successive fourth powers extends between them. The coefficient 2 in the square-root error term is best possible. | [Arbitrary nonnegative weights](projects/fourth-powers/Questions.lean) are allowed. The sharpness example uses that freedom. |
| [Sparse samples](projects/sparse-samples/) | Under a continuous detection implication and summability estimates, every fixed positive integral power grid still detects exponents above a specified bound. | The [continuous implication and approximation](projects/sparse-samples/Questions.lean) are explicit inputs. |
| [Frequency recovery](projects/frequency-recovery/) | A quantitative connection between simultaneous approximation and the ability of a sampling scheme to distinguish nearby waves. | [Eight statements](projects/frequency-recovery/Questions.lean) include the needed separation and signal assumptions. The [π application](projects/frequency-recovery/bridge/Frequencies.lean) uses OpenAI’s separate proof. The five illustrated zeta zeros are already known. |
| [Signed errors](projects/signed-prime-errors/) | A recurrence result for geometric samples and a finite endpoint test imply repeated sign changes under explicit inequalities. | [The signed wave representation and bounds](projects/signed-prime-errors/Questions.lean) enter as hypotheses. [Interval arithmetic](projects/signed-prime-errors/certificate.py) is separate from Lean. |

## Algebraic independence

An algebraic relation is a polynomial equation in the numbers being studied. To rule one out, it can help to vary one number while keeping all the others fixed in the algebraic sense of a derivation. The four projects here use [OpenAI’s discrepancy theorem](CREDITS.md#exponentials-and-logarithms). The local Lean files state exactly where it enters. The [additional proof checks](VERIFICATION.md) supply the original theorem to those deductions.

### [Waves on a ball](projects/weighted-waves/)

Write a whole number $k\ge0$ on each edge of a tetrahedron. Take the difference of the two frequency vectors at the ends. Does the resulting wave integrate to zero over the unit ball when weighted by $(1-\|t\|^2)^k$? **Every choice of the six powers is possible.** You can approximate any target tetrahedron in all six distances after rescaling, although a right angle would force an impossible equation if attained exactly.

In odd dimension $d\ge3$, the [exact criterion](projects/weighted-waves/Questions.lean) for directed tests is at most $d+1$ points and equal powers in both directions. Every solution is affinely independent. A common power gives ordinary orthogonality for a single measure. Varying the power gives a separate test for each pair.

A fifth point in dimension three would force a nonzero polynomial relation among the distinct lengths. The paper proves joint algebraic independence across all orders, using OpenAI’s discrepancy theorem. [Binyamini, Kiro, Kozma and Pila](https://arxiv.org/abs/2610.28477v1) gave the earlier odd-dimensional unweighted argument under Schanuel’s conjecture. The mixed-order argument and the approximation of shapes are developed here. The disk is outside the result.

The restriction to one power matters. In three dimensions take a line of frequencies spaced $2\pi$ apart. Each pair can pass a test with weight $1+c(1-\|t\|^2)^2$ for a suitable positive $c$ depending on the pair. Both this infinite example and the approximation construction use direct proofs without the arithmetic input.

[Illustrated proof](projects/weighted-waves/Waves-on-a-ball.pdf) · [Lean conclusions](projects/weighted-waves/Proof.lean) · [Six-edge experiment](projects/weighted-waves/experiment/Waves.html) · [Rational interval check](projects/weighted-waves/examples.py) · [Combined check](projects/weighted-waves/checks/combined.txt)

### [Which numbers can two calculations share?](projects/overlap/)

Take the real logs of 6 and 2, or those of 15 and 5, and close each list under algebraic operations and roots. Both calculations give $\log 3$ by subtraction. Their intersection is exactly the algebraic closure inside the complex numbers of $\mathbb Q(\log 3)$. The proof tracks the rational vector space of inputs to exponential and logarithmic steps. It explains when two much longer calculations can share information.

[Illustrated argument](projects/overlap/How-two-calculations-overlap.pdf) · [Admissible fields and schedules](projects/overlap/Questions.lean) · [Proof applications](projects/overlap/clients.txt)

### [What do exponential equations force?](projects/exponential-relations/)

Consider $\exp(x)+\exp(x^2)=3+x$. For its unique positive solution, $x$ and $\exp(x)$ are algebraically independent, even over a larger field given in the formal statement. The second exponential is determined by subtraction. The more general results distinguish genuine extra equations from copies arising after shifting all the exponents in a row.

[Worked notes on four families](reading/exponentials/) · [All 37 implications](projects/exponential-relations/Clients.lean) · [Combined check](projects/exponential-relations/checks/combined.txt)

### [How many rounds of logarithms are needed?](projects/log-digits/)

In one round, take exponentials and logarithms of numbers already available, then close algebraically. An eligible path with starting cost $d$ and cost $b$ at time $d$ has cost $\max(d-k,k+b-d)$ at step $k$. The decline and the subsequent rise are fixed by just two values. Additional results classify when different digit streams become algebraically entangled.

[Precise conditions](projects/log-digits/Questions.lean) · [Examples and proofs](projects/log-digits/Reading-a-number-in-logarithms.pdf) · [Applied targets](projects/log-digits/clients.txt)

## Finite information and errors

### [A message in the number 2](projects/message-in-two/)

A sender chooses digits $b_i$ and bounded positive tails $x_i$ with $x_0=2$ and $\exp(x_i)=x_{i+1}+b_i+2$. Encode the next symbol by the digit modulo the alphabet size. Four symbols are possible, five are impossible. For four symbols the smallest maximum digit falls from 374 to 371 when the encoder sees one symbol ahead. Seeing the entire future gives no further saving. The choice of representation carries the message.

[Proof](projects/message-in-two/A-message-in-the-number-2.pdf) · [Definitions](projects/message-in-two/Questions.lean) · [Offline experiment](projects/message-in-two/experiment/Encode.html)

### [Partial views](projects/partial-views/)

The [opening puzzle](README.md#a-puzzle-you-can-check-by-hand) has an exact finite optimization behind it. The project gives a reduction for arbitrary pair limits and a separate set of results for measurements respecting the same cancellative operation. The latter assumption matters. Symmetry alone does not give the same capacity bound.

[Proof](projects/partial-views/What-can-a-measurement-hide.pdf) · [Formal target list](projects/partial-views/targets.txt) · [Relation to Frohmader’s work](CREDITS.md#measurements-and-coding)

### [Recovery when every report has an error](projects/damaged-readings/)

Suppose a matrix varies polynomially with degree at most $h$. At $N$ different points, each column is corrupted at most $u$ times and each row at most $v$ times. If $u+h+v<N$, the true graph can be recovered everywhere, even when every observation has some error. A second theorem gives the minimum cost of imposing a particular answer at one site by summing the dimensions that remain inaccessible at successive budgets.

[Proof](projects/damaged-readings/When-every-reading-is-wrong.pdf) · [Cost definition](projects/damaged-readings/Questions.lean) · [All formal targets](projects/damaged-readings/targets.txt) · [Offline experiment](projects/damaged-readings/experiment/Recover.html)
