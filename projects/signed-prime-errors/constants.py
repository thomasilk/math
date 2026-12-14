#!/usr/bin/env python3
"""Ball-arithmetic certificate for q = 18480 and d = 9239.

Build the Dirichlet logarithmic derivatives at 1 using multiplicative
DFTs of Hurwitz zeta values. To avoid a q*d loop of special functions,
convolve the Taylor coefficients in the prime aspect. The only omitted
terms are covered by explicit ball radii. See the accompanying note.
"""
from flint import arb, acb, arb_poly, arb_series, ctx
from itertools import product
from math import gcd, prod, isqrt
import argparse

Q, D = 18480, 9239
MODS = (16, 3, 5, 7, 11)
ORDERS = (2, 4, 2, 4, 6, 10)
PHI = prod(ORDERS)
UNITS = [i for i in range(1, Q) if gcd(i, Q) == 1]


def verify(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def table():
    """Chinese remainder representation in cyclic coordinates."""
    flat = []
    for a, b, c, e, f, g in product(*map(range, ORDERS)):
        coords = ((-1)**a * 5**b, 2**c, 2**e, 3**f, 2**g)
        flat.append(sum((Q // m) * pow(Q // m, -1, m) * v
                        for m, v in zip(MODS, coords)) % Q)
    verify(sorted(flat) == UNITS, "cyclic coordinates")
    return flat


def transform(values, units):
    """All characters in the same order, principal first."""
    v = [acb(values[a]) for a in units]
    stride = PHI
    for m in ORDERS:
        stride //= m
        for start in range(0, PHI, stride * m):
            for i in range(start, start + stride):
                line = slice(i, i + m * stride, stride)
                v[line] = acb.dft(v[line])
    return v


def chi(n):
    v = pow(n, (D-1)//2, D)
    return -1 if v == D-1 else v


def taylor(s, J, L):
    """Enclosures at 1 or 1/2 for all twisted Hurwitz combinations.

    s=1 returns the value and first derivative. s=1/2 returns value only.
    For each k, remove the first term for k<L, then expand in a/Q.
    """
    deriv = s == 1
    prec = 2 if deriv else 1
    arg = [arb(k)/D + int(k < L) for k in range(D)]
    # chi(a+Q*k) = chi(a-Q*i) when k=-i. Fold linear convolution.
    leg = [chi(Q*k) for k in range(D)]
    verify(sum(leg) == 0, "Legendre character")
    left = arb_poly(leg)
    r = pow(Q, -1, D)
    shifts = {a: (a*r) % D for a in UNITS}
    ts = {a: arb(a)/Q for a in UNITS}
    vals = {a: arb(0) for a in UNITS}
    ders = {a: arb(0) for a in UNITS}
    poch = [arb(1)]
    H = [arb(0)]
    for j in range(1, J+1):
        poch.append(-poch[-1]*(s+j-1)/(D*j))
        H.append(H[-1]+1/(s+j-1))
    for j in range(J, -1, -1):
        point = arb_series([s+j, 1], prec)
        terms = [point.zeta(x, deriv and j == 0) for x in arg]
        val = [z[0] for z in terms]
        cv = left * arb_poly([val[0]] + val[:0:-1])
        if deriv:
            dv = [z[1]+h*H[j] for z, h in zip(terms, val)]
            cd = left * arb_poly([dv[0]] + dv[:0:-1])
        for a in UNITS:
            k = shifts[a]
            vals[a] = vals[a]*ts[a] + poch[j]*(cv[k]+cv[k+D])
            if deriv:
                ders[a] = ders[a]*ts[a] + poch[j]*(cd[k]+cd[k+D])
    # Bound D^s * sum_{n>=L} n^(-s-j), with the geometric tail in j.
    N = J+1
    radius = (arb(D)/L)**s * (1+arb(L)/(N+s-1)) * arb(L)**(-N)/(1-arb(1)/L)
    logfactor = N+arb(1)/(L-1)+arb(D*L).log()+1
    delta = arb(0, radius.upper())
    ddelta = arb(0, (radius * logfactor).upper())
    for a in UNITS:
        vals[a] += delta
        if deriv:
            ders[a] += ddelta
        for k in range(L):
            v = D/(k+ts[a])
            term = chi(a+Q*k) * v**s
            vals[a] += term
            if deriv:
                ders[a] += term * v.log()
    return vals, ders


def direct(s, targets):
    """Independent literal d-term sum for a handful of entries."""
    prec = 2 if s == 1 else 1
    z = arb_series([s, 1], prec)
    for a in targets:
        sums = sum((chi(a+Q*k)*z.zeta(arb(a+Q*k)/(Q*D), s == 1)
                    for k in range(D)), arb_series(0, prec))
        yield a, sums


def values(s, units, J, L, audit):
    vals, ders = taylor(s, J, L)
    p = arb_series([s, 1], 2 if s == 1 else 1)
    u = {a:p.zeta(arb(a)/Q, s == 1) for a in units}
    if audit:
        for a, sums in direct(s, [1, 13, Q//2-1, Q-1]):
            verify(vals[a].overlaps(sums[0]), f"direct value at {a}")
            if s == 1:
                verify(ders[a].overlaps(sums[1]), f"direct derivative at {a}")
        print("Four direct d-term cross-checks passed at", s)
    tw = transform(vals, units)
    un = transform({a:z[0] for a,z in u.items()}, units)
    if s == 1:
        dtw = transform(ders, units)
        dun = transform({a:z[1] for a,z in u.items()}, units)
        # For (s-1)*sum zeta(s,a/Q), constant term PHI, linear term un[0].
        principal = un[0]/PHI - arb(Q).log()
        check = arb.const_euler()+sum(arb(p).log()/(p-1) for p in (2,3,5,7,11))
        verify(principal.real.overlaps(check) and 0 in principal.imag,
               "principal derivative")
        ratios = sum(f/z for f,z in zip(dtw,tw)) - un[0]/PHI
        ratios -= sum(f/z for f,z in zip(dun[1:],un[1:]))
        result = (ratios-1)/PHI-arb(D).log()
        verify(0 in result.imag and result.real.is_finite(), "conjugates or nonvanishing")
        return result.real
    for name, vec, m in [("untwisted", un, Q), ("twisted", tw, Q*D)]:
        norms = [abs(z)/arb(m).sqrt() for z in vec]
        verify(all(r > 0 for r in norms), name+" central nonvanishing")
        print(name, "minimum absolute central value lies in",
              min(r.lower() for r in norms).union(min(r.upper() for r in norms)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=128)
    parser.add_argument("--terms", type=int, default=27)
    parser.add_argument("--cut", type=int, default=8)
    parser.add_argument("--central", action="store_true")
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    ctx.prec = args.bits
    verify(1 < args.cut <= D and args.terms >= 3, "Taylor range")
    verify(all(D % k != 0 for k in range(2, 1+isqrt(D))), "primality")
    verify(Q//2-1 == D and all(chi(p) == 1 for p in (2,3,5,7,11)), "splitting")
    units = table()
    c = values(arb(1), units, args.terms-1, args.cut, args.audit)
    print("G(1) =", c)
    if args.central:
        values(arb(1)/2, units, args.terms-1, args.cut, args.audit)


if __name__ == "__main__":
    main()
