#!/usr/bin/env python3
"""Regenerate the illustrative curve. These floating-point points are
not used by certificate.py, which checks every interval with balls."""
from math import log, sqrt
from pathlib import Path
from sieve import powers
from constants import D, PHI

knots = iter(powers(10**9))
c = -0.00372178907874566426
v, w = -c, log(D)+c
m, p, a = next(knots)
out = []
for k in range(501):
    x = 10**(4+k/100)
    while m <= x:
        v += a*log(p)/m
        w += a*log(p)
        m,p,a = next(knots, (10**12,1,0))
    y = (v*x-w-(x-1)*log(x)/PHI)/sqrt(x)
    out.append(f"({k/100:.2f},{y:.8f})")
here = Path(__file__).parent
(here/"curve.tex").write_text("\\draw[line width=1.1pt,accent] plot coordinates {\n"
                              +"\n".join(out)+"\n};\n")
