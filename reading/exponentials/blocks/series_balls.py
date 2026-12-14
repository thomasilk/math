"""Certify a table for the positive solutions of
      sum(exp(x**j), j=1..m) = m + 1 + r*x.
The limit has sum(exp(x**j)-1, j>=1) = 1 + r*x.
Requires python-flint 0.9.0. A separate verifier uses only Python integers.

Run with --write to regenerate the two JSON files. Without it, every
number is rechecked, with optional extra precision for a tighter test.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from flint import ctx, arb, __version__
import json

HERE = Path(__file__).parent
SLOPES = ("-1", "0", "1/2", "1")
SIZES = list(range(2, 25)) + [32, 40, 48, 64, 96, 128, 192, 256, 512, 1024]


def real(r):
    t = Fraction(r)
    return arb(t.numerator) / t.denominator


@lru_cache(None)
def order(bits):
    n, fact = 3, 2
    while fact < 1 << (bits + 16):
        fact *= n
        n += 1
    return n, fact  # fact = (n-1)!


def sums(x, m, degree, rigorous=True):
    """Exchange j and the exponential's Taylor index k.
    m=0 denotes the infinite series. For 0<=x<=3/4 the positive
    tails after order n for F, F' and F'' are each <1024/(n-1)!.
    Only values are needed for finite m. Its analytic derivative is
    used solely to propose candidate brackets.
    """
    if rigorous and not (x >= 0 and x <= real("3/4")):
        raise ArithmeticError("Argument outside certified range")
    if m and degree and rigorous:
        raise ValueError("Only values of the finite sum are certified")
    n, fac = order(ctx.prec)
    f, g, j = arb(0), arb(0), arb(0)
    fact = 1
    t = arb(1)
    for k in range(1, n+1):
        t *= x
        fact *= k
        a = 1-t
        y = t**m if m else arb(0)
        f += t*(1-y) / a / fact
        if degree:
            # The accumulated derivatives are x F' and x^2 F''.
            g += k*t*(1 - (1 + m*a)*y) / (a*a) / fact
        if degree == 2:
            j += (k*(k-1)*t/(a*a) + 2*k*k*t*t/(a*a*a)) / fact
    if degree:
        g /= x
    if degree == 2:
        j /= x*x
    if rigorous:
        e = arb(0, arb(1024) / fac)
        return f+e, g+e, j+e
    return f, g, j


def seed(r, m, bits):
    """Newton steps are exploratory. The endpoint test is the proof."""
    b = 96
    ctx.prec = b
    x = real("3/4")
    for _ in range(9):
        f, g, _ = sums(x, m, 1, False)
        x = (x - (f-1-real(r)*x)/(g-real(r))).mid()
    while b < bits+104:
        b = min(2*b, bits+104)
        ctx.prec = b
        f, g, _ = sums(x, m, 1, False)
        x = (x - (f-1-real(r)*x)/(g-real(r))).mid()
    return int((x*(1 << bits)).floor().unique_fmpz())


def certify(r, m, bits, extra):
    k = seed(r, m, bits)
    ctx.prec = bits + 120 + extra
    a, b = arb(k)/(1<<bits), arb(k+1)/(1<<bits)
    if not (a > 0 and b < real("3/4")):
        raise ArithmeticError("Boundary")
    if not (sums(a,m,0)[0] < 1+real(r)*a and sums(b,m,0)[0] > 1+real(r)*b):
        raise ArithmeticError((r,m,"No sign change"))
    return a.union(b), {"bits":bits,"floor_hex":format(k,"x")}


def decimal(x, digits, sci=False):
    sign = ""
    if x < 0:
        sign, x = "-", -x
    if not x > 0:
        raise ArithmeticError("Uncertain sign")
    e = 0
    if sci:
        while x < 1:
            x *= 10
            e -= 1
        while x >= 10:
            x /= 10
            e += 1
    D = 10**digits
    c = (x*D).floor().unique_fmpz()
    if c is None:
        raise ArithmeticError(("Ambiguous digit", x))
    c = int(c)
    return sign+f"{c//D}.{c%D:0{digits}d}"+(f"e{e:+d}" if sci else "")


def precision(m):
    return 340 + 5*(m+1)


def family(r, extra):
    rho, lim = certify(r, 0, precision(max(SIZES))+64, extra)
    _, d, j = sums(rho, 0, 2)
    d -= real(r)
    if not d > 0:
        raise ArithmeticError("Derivative")
    a = 1/((1-rho)*d)
    b = a*a/rho
    c = (1/(2*(1-rho*rho))+a/((1-rho)**2)-j*a*a/2)/d
    z = 3*a**3 / (2*rho**2)
    out = {"slope":r,"rho":decimal(rho,48),"D":decimal(d,36),"A":decimal(a,36),
           "B":decimal(b,36),"C":decimal(c,36),"third_limit":decimal(z,36),"rows":[]}
    cert = {"slope":r, "limit":lim, "roots":[]}
    print("Slope",r,"rho",out["rho"],"A",out["A"],flush=True)
    for m in SIZES:
        x, key = certify(r, m, precision(m), extra)
        p = m+1
        q = rho**p
        gap = x-rho
        ratio = gap/q
        second = (ratio-a)/(p*q)
        third = (ratio-a-(b*p+c)*q)/(p*q)**2
        if not gap > 0:
            raise ArithmeticError("Gap")
        out["rows"].append({"m":m,"x":decimal(x,48),"exp_x":decimal(x.exp(),48),
            "gap":decimal(gap,24,True),"ratio":decimal(ratio,24),
            "second":decimal(second,24),"third":decimal(third,24)})
        cert["roots"].append(dict(m=m,**key))
    last = out["rows"][-1]
    print("Size",last["m"],"gap",last["gap"],"third",last["third"],flush=True)
    return out,cert


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--extra", type=int, default=0)
    args = ap.parse_args()
    if args.extra < 0:
        raise ValueError("Use nonnegative extra bits")
    print("python-flint", __version__, "extra bits", args.extra)
    tables, keys = [], []
    for r in SLOPES:
        row, cert = family(r, args.extra)
        tables.append(row)
        keys.append(cert)
    for name, data in (("series.json",tables),("brackets.json",keys)):
        path = HERE/name
        if args.write:
            path.write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
        elif json.loads(path.read_text(encoding="utf8")) != data:
            raise ArithmeticError(name+" differs")
    print("Certified",len(tables)*len(SIZES),"finite roots,",
          len(tables),"limits, and",len(tables)*(len(SIZES)*6+6),"decimal cells.")


if __name__ == "__main__":
    main()

