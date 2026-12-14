# How to trust the integer table

The table encloses E(n) = [log P(n) − n³ log 2]/n² in natural logarithms. A row n,a,b means a/10¹⁰ ≤ E(n) ≤ b/10¹⁰. All divisions on nonnegative integers in the generator round down. The argument here is an analysis of the code, separate from the Lean proof.

## Prime powers and factor queries

Each prime p contributes one copy of log p at every positive power pᵃ that is at most the argument of L. Thus each prime power has a single contribution. Up to N² every composite has a prime divisor at most N, and every power with exponent ≥ 2 has base at most N. A small sieve through N is enough to prepare all these higher powers. In the block containing 1, the code excludes 1 from the primes.

The running sum in `staircase.cpp` encloses log L(x) at every x. In a block with endpoints lo, hi, the indices j with lo ≤ floor(n³/j) ≤ hi are precisely

    max(n, 1 + floor(n³/(hi+1))) ≤ j ≤ min(2n, floor(n³/lo)).

For fixed n the range of possible quotients is from floor(n²/2) to n². The lower limit is nondecreasing with n, which justifies the early break in the block loop. The one zero argument at n = 1 contributes nothing. The code counts queries too.

## A lower estimate and its error

Let Q = 2⁶². Every logarithm is stored as a lower integer measured in units of 1/Q and a width in the same units. For p = 2ᵏ v with 1 ≤ v < 2 set u = (v−1)/(v+1). The same routine handles log 2 at u = 1/3. In both cases 0 ≤ u ≤ 1/3 and

    log v = 2(u + u³/3 + ⋯ + u³⁹/39) + tail,
    0 ≤ tail ≤ 2/(41 · 3⁴¹ · (1−1/9)) < 1/Q.

All the operations on the retained terms are monotone in nonnegative inputs and rounded downward. The initial approximation z/Q of u loses less than one unit. Squaring it to get w/Q loses at most 2/3 units from the input, plus less than one from rounding. An odd power computed from the preceding one has error at most 5/9 + 2 + 1 < 5 units if its predecessor has error at most 5 units. Division by an odd integer costs at most one further unit. There are 20 terms and a factor of 2. Thus fewer than 241 units are lost including the tail. A width of 256 works for this routine. Combining k copies of log 2 with log v gives width 256(k+1).

Summing lower bounds and widths separately preserves the enclosure. For the subtracted term use the upper bound when computing the lower endpoint, and the lower bound for the upper endpoint. Signed outward rounding follows from floor(−x) = −ceil(x) for x ≥ 0.

## Why the integer types suffice

For 1 ≤ N ≤ 32768, N² ≤ 2³⁰ and N³ ≤ 2⁴⁵. Sieve positions, the final multiplication after an eligible high power, quotients, log arguments and counters fit in unsigned 64-bit words. The logarithm routine multiplies two factors at most Q in a 128-bit word. Its doubled sum is at most Q log 2. A prime has k ≤ 30, so its width is at most 7936 and its lower bound at most 21Q. There is at most one contribution at an integer. The entire sum for any n includes at most (n+1)n² contributions, with repeats counted.

- Width ≤ (N+1)N² · 7936 < 2⁵⁹, within the unsigned 64-bit field.
- Lower estimate ≤ (N+1)N² · 21Q < 2¹¹⁴. Adding the width and subtracting the target are safe in signed 128-bit integers.
- The denominator Qn² is at most 2⁹². After division, the remainder times 10¹⁰ is less than 2¹²⁶. The integer part in absolute value is smaller than 22(n+1)+n < 10⁶, so the final scaled result fits in a signed 64-bit word.

## What was rerun

- The optimized and sanitizer builds produced byte-identical tables with 32,768 data rows. Widths are at most two units of 10⁻¹⁰. The checksum is in checks/integers.txt.
- [exact.py](exact.py) builds the actual least common multiples and products with Python integers through n = 64. It checks all four comparisons directly and compares a 64-digit decimal logarithm with each interval.
- [cross.py](cross.py) uses a separate odd-number sieve and counts the copies of each prime power m ≤ n² directly as min(n+1, floor(n³/m) − n + 1). It never loops over j. All 30 extended-precision spot checks, including n = 32768, fell inside the integer intervals.
- [spectrum.py](spectrum.py) uses the interval midpoints and a finite weighted Fourier scan. [compare.py](compare.py) obtains the reference zeros separately. These floating point comparisons can illustrate an infinite limit and miss some zero heights. The proof of the equivalences is independent of every row in the table.

