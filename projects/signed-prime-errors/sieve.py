"""Exact integer enumeration of prime powers m = 1 (mod Q)."""
from array import array
from math import gcd, isqrt
from constants import D, Q, chi


def powers(X):
    """Yield m, base prime, and the factor multiplying log p."""
    h = (X-1)//Q
    mark = array("Q", [0])*(h+1)
    r = isqrt(X)
    composite = bytearray(r+1)
    for p in range(2, r+1):
        if composite[p]:
            continue
        if p*p <= r:
            composite[p*p::p] = b"\1"*((r-p*p)//p+1)
        if gcd(p, Q) != 1:
            continue
        start = (-pow(Q, -1, p)) % p
        for k in range(start, h+1, p):
            mark[k] = p
    weights = [1-chi(i) for i in range(D)]
    for k in range(1, h+1):
        m = 1+k*Q
        w = weights[m % D]
        if w == 0:
            continue
        p = mark[k]
        if p:
            v = m
            while v % p == 0:
                v //= p
            if v > 1:
                continue
        else:
            p = m
        yield m, p, w
