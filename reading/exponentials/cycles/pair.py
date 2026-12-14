#!/usr/bin/env python3
"""Certify a decimal enclosure of the unique real pair in the note.

Decimal arithmetic only suggests candidate endpoints.
All comparisons in verify() use rational numbers and a bounded series tail.
This is a numerical companion, independent of the Lean proof.
"""
from decimal import Decimal as D, localcontext, ROUND_FLOOR
from fractions import Fraction as F
import argparse


def candidates(digits):
    with localcontext() as ctx:
        ctx.prec = digits + 40
        step = D(10) ** -digits
        a, b = D(1), D(2)
        for _ in range(4 * (digits + 15)):
            x = (a + b) / 2
            y = (x*x + 3).ln()
            if x.exp() < y*y + 2:
                a = x
            else:
                b = x
        u = a.quantize(step, rounding=ROUND_FLOOR)
        # Leave room to certify the sign even when a is close to a grid point.
        xl, xr = u - step, u + 2 * step
        eps = step * D("1e-8")
        yl = (xl*xl + 3).ln().quantize(eps, rounding=ROUND_FLOOR) - eps
        yr = (xr*xr + 3).ln().quantize(eps, rounding=ROUND_FLOOR) + 2 * eps
        return tuple(map(str, (xl, xr, yl, yr)))


def exp_interval(t, n):
    """Terms through n. After the first omitted term, ratios are at most t/(n+2)."""
    if not (0 < t < 2 and n >= 1):
        raise ValueError("outside the certified range")
    a, b = t.numerator, t.denominator
    # After k steps den is b^k k! and num/den is the partial sum.
    num = den = power = 1
    for k in range(1, n+1):
        power *= a
        num = num * (b*k) + power
        den *= b*k
    ratio = (n+1) * (b*(n+2) - a)
    return F(num, den), F(num*ratio + power*a*(n+2), den*ratio)


def verify(box, digits):
    xl, xr, yl, yr = map(F, box)
    if not (1 < xl < xr < yl < yr < 2):
        raise ValueError("the box is not strictly ordered")
    unit = F(1, 10**digits)
    if max(xr-xl, yr-yl) > 3*unit:
        raise ValueError("width too large")
    n = digits + 50
    # exp(yl) < xl² + 3 and exp(yr) > xr² + 3.
    a = xl*xl + 3 - exp_interval(yl, n)[1]
    b = exp_interval(yr, n)[0] - xr*xr - 3
    # g(xl) < 0 and g(xr) > 0 using the preceding two inequalities.
    c = yl*yl + 2 - exp_interval(xl, n)[1]
    d = exp_interval(xr, n)[0] - yr*yr - 2
    if not all(m > 0 for m in (a, b, c, d)):
        raise ArithmeticError("failed rational comparison")
    return n


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--digits", type=int, default=45)
    args.add_argument("--box", nargs=4, metavar=("XL", "XR", "YL", "YR"))
    opt = args.parse_args()
    if not 3 <= opt.digits <= 250:
        args.error("use 3 to 250 digits")
    box = tuple(opt.box) if opt.box else candidates(opt.digits)
    n = verify(box, opt.digits)
    print("x in (" + box[0] + ", " + box[1] + ")")
    print("y in (" + box[2] + ", " + box[3] + ")")
    print(f"Widths at most 3 * 10^(-{opt.digits}). Exact comparisons passed through term {n}.")

