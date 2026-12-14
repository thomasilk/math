#!/usr/bin/env python3
"""Exercise the rational bounds and compare the recurrence with direct summation."""
from fractions import Fraction as F
from math import factorial
from pair import candidates, verify, exp_interval

for t in (F(1, 10), F(173, 100), F(1999999, 1000000)):
    for n in (1, 2, 5, 33, 70):
        s = sum(t**k / factorial(k) for k in range(n+1))
        first = t**(n+1) / factorial(n+1)
        assert exp_interval(t, n) == (s, s + first / (1 - t / (n+2)))
print("All 15 term-by-term comparisons passed")
for d in (3, 6, 9, 15, 20, 37, 45, 57, 80, 100, 150, 200, 250):
    n = verify(candidates(d), d)
    print(d, "digits and", n, "terms passed")
for bad in [("1.45", "1.4500001", "1.61", "1.6100001"),
            ("1.55", "1.4", "1.5", "1.7"),
            ("1.4", "1.6", "1.7", "1.8")]:
    try:
        verify(bad, 5)
    except (ValueError, ArithmeticError):
        print("Rejected inconsistent endpoints", bad)
    else:
        raise AssertionError(bad)

