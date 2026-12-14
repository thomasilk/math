#!/usr/bin/env python3
"""Check the signed-wave inequalities in the note. Run with Python 3 and
python-flint 0.9.0. All decisive real inequalities use ball arithmetic.
"""
from flint import arb, ctx
from constants import Q, D, PHI, values, verify, table, chi
from sieve import powers
from math import isqrt
import argparse


def interval(c):
    L, U = 10**4, 10**9
    alpha = arb(1)/PHI
    logd = arb(D).log()
    # H(x) = x*A - B - alpha * (x-1)*log(x). Every new prime power
    # supplies an affine lower bound that is exact up to the next knot.
    A, B = -c, logd+c
    def H(t):
        return A*t-B-alpha*(t-1)*arb(t).log()
    print("Wave at 1", H(1))
    verify(H(1) < -arb("9.12"), "negative witness")
    gamma = arb("0.003")
    knots = list(powers(U))
    verify(knots and knots[0][0] > L, "first knot")
    l = L
    margins = []
    anchors = [L, 2**14, 2**17, 2**19, 10**6, 10**7, 10**8, 504005041, U]
    observed = {}
    for u, p, w in knots + [(U, 0, 0)]:
        verify(l < u, "increasing")
        left = H(l)/arb(u).sqrt()
        right = H(u)/arb(u).sqrt()
        verify(left > gamma and right > gamma, f"endpoint failure at {l}, {u}")
        margins.extend([(left,l,u,"left"),(right,l,u,"right")])
        for x in anchors:
            if l <= x <= u:
                observed[x] = H(x)/arb(x).sqrt()
        if p:
            t = w*arb(p).log()
            A += t/u
            B += t
        l = u
    print(len(knots), "knots,", len(knots)+1, "closed intervals")
    worst = min(margins, key=lambda a:a[0].lower())
    print("Smallest certified endpoint ratio", *worst)
    for x in anchors:
        print("Wave at", x, observed[x])
    verify(observed[2**19] > arb("0.234"), "binary witness")
    return knots


def inspect_knots(knots):
    """Independent check of all contributors used as lower bounds."""
    from sympy import isprime
    squares = {(k*k) % D for k in range(1,D)}
    for m,p,w in knots:
        verify(m % Q == 1 and isprime(p), "prime witness")
        n = m
        while n % p == 0:
            n //= p
        verify(n == 1, "prime power")
        expected = 1 if m % D == 0 else (0 if m % D in squares else 2)
        verify(w == expected, "quadratic weight")
    print("All",len(knots),"knots checked independently.")


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--terms", type=int, default=27)
    ap.add_argument("--cut", type=int, default=8)
    ap.add_argument("--bits", type=int, default=128)
    ap.add_argument("--central", action="store_true")
    ap.add_argument("--audit", action="store_true")
    args = ap.parse_args()
    ctx.prec = args.bits
    verify(1 < args.cut <= D and args.terms >= 3, "Taylor range")
    verify(all(D % k != 0 for k in range(2, 1+isqrt(D))), "primality")
    verify(Q//2-1 == D and all(chi(p) == 1 for p in (2,3,5,7,11)), "splitting")
    units = table()
    c = values(arb(1), units, args.terms-1, args.cut, args.audit)
    print("G(1)", c)
    verify(arb("-0.003721789078745665") < c < arb("-0.003721789078745664"),
           "stated decimal enclosure")
    knots = interval(c)
    if args.audit:
        inspect_knots(knots)
    if args.central:
        values(arb(1)/2, units, args.terms-1, args.cut, args.audit)
    print("All requested ball checks passed.")


if __name__ == "__main__":
    run()
