"""Reproduce the sample table using only the Python standard library (3.11+).

Two calculations agree on the smaller inputs. The first is a prime sieve.
The second recovers the von Mangoldt function by divisor inversion.
Finite numerical checks cannot establish any statement about all large x.
"""
from decimal import Decimal as D, getcontext
from math import isqrt, log, fsum
from sys import stdout
import csv

getcontext().prec = 46
gamma = D("0.57721566490153286060651209008240243104215933593992")
pi = D("3.14159265358979323846264338327950288419716939937510")


def weights(limit):
    possible = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if possible[p]:
            possible[p*p::p] = b"\x00" * ((limit-p*p)//p + 1)
    for p in range(2, limit + 1):
        if possible[p]:
            lp = D(p).ln()
            m = p
            while m <= limit:
                yield m, lp
                m *= p


def check(limit):
    # log(n) = sum_{m|n} Lambda(m)
    coeff = [0.0] + [log(n) for n in range(1, limit + 1)]
    for m in range(2, limit + 1):
        for j in range(2*m, limit + 1, m):
            coeff[j] -= coeff[m]
    return coeff


def correction(x):
    # The omitted tail of sum x^(-2k)/(2k(2k+1)) is bounded by the
    # next term times 1/(1-x^(-2)), for x > 1.
    if x == 1:
        return (2*pi).ln() - 1 + D(2).ln()
    z = D(1)/(x*x)
    w = z
    k = 1
    total = D(0)
    while True:
        t = w / (2*k*(2*k+1))
        if t / (1-z) < D("1e-40"):
            return ((2*pi).ln() - total)/D(x).sqrt()
        total += t
        w *= z
        k += 1


def main():
    ns = [1, 2, 3, 5, 6, 8, 10, 12, 16, 20, 25, 30, 32]
    samples = [n**4 for n in ns]
    limit = samples[-1]
    primepowers = sorted(weights(limit))
    assert len(primepowers) > 80000
    small = 10000
    other = check(small)
    out = csv.writer(stdout, lineterminator="\n")
    out.writerow(["n", "x", "sqrt_x_times_R", "elementary_part", "remaining_signal"])
    a, b = D(0), D(0)
    i = 0
    for n, x in zip(ns, samples):
        while i < len(primepowers) and primepowers[i][0] <= x:
            m, lm = primepowers[i]
            a += lm/m
            b += lm
            i += 1
        obs = D(x).sqrt()*(a-b/x-D(x).ln()+1+gamma)
        if x <= small:
            s = fsum(other[m] * ((x-m)/(m*x)) for m in range(1, x+1))
            test = x**0.5 * (s-log(x)+1+float(gamma))
            assert abs(float(obs)-test) < 2e-10
        term = correction(x)
        record = [obs, term, obs-term]
        out.writerow([n, x] + [f"{v:.12f}" for v in record])
    # At x=1 all the complex powers equal 1, independently of RH.
    assert abs((1 + gamma - correction(1)) - (2 + gamma - (4*pi).ln())) < D("1e-41")


if __name__ == "__main__":
    main()
