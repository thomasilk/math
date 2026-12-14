"""Certify the roots of exp(x) + exp(x**d) = 3 for d >= 2.

Every inequality is checked with integers. Each endpoint represents an
integer times 2**(-bits). Decimal output is truncated, with all displayed
digits certified. Run without arguments for the data used in the note.
"""
import argparse
import json
from pathlib import Path


def ceil_div(a, b):
    return -((-a) // b)


def mul(a, b, unit):
    """Product of two nonnegative real intervals."""
    return a[0]*b[0]//unit, ceil_div(a[1]*b[1], unit)


def power(a, n, unit):
    y = unit, unit
    while n:
        if n % 2:
            y = mul(y, a, unit)
        n //= 2
        if n:
            a = mul(a, a, unit)
    return y


def exponential(ab, unit):
    """For x in [0,1] enclose exp(x) by the positive Taylor series.

    At k >= 1, every subsequent term is at most half the preceding
    term. Hence the remaining tail is bounded by the current term.
    """
    a,b = ab
    if not 0 <= a <= b <= unit:
        raise ValueError("Input outside [0,1]")
    lo = hi = oldlo = oldhi = unit
    k = 0
    while True:
        k += 1
        oldlo = oldlo*a//(unit*k)
        oldhi = ceil_div(oldhi*b, unit*k)
        lo += oldlo
        hi += oldhi
        if oldhi <= 1:
            return lo, hi + oldhi


def bounds(d, x, unit):
    a,b = exponential((x,x), unit)
    if d == 0:
        return a - 2*unit, b - 2*unit
    c,e = exponential(power((x,x), d, unit),unit)
    return a + c - 3*unit, b + e - 3*unit


def bracket(d, unit, steps):
    """Use d=0 for the separate equation exp(x)=2."""
    a,b = 0,unit
    if bounds(d,a,unit)[1]>=0 or bounds(d,b,unit)[0]<=0:
        raise ArithmeticError("Initial bracket failure")
    for _ in range(steps):
        mid = (a+b)//2
        lo,hi = bounds(d,mid,unit)
        if lo>0:
            b = mid
        elif hi<0:
            a = mid
        else:
            raise ArithmeticError("Use a finer working grid")
    if bounds(d,a,unit)[1]>=0 or bounds(d,b,unit)[0]<=0:
        raise ArithmeticError("Final endpoint failure")
    return a,b


def decimal_interval(ab, unit, digits, science=False):
    a,b = ab
    if a <= 0 or b < a:
        raise ArithmeticError("Expected a positive interval")
    exponent = 0
    if science:
        while a < unit:
            a,b,exponent = a*10,b*10,exponent-1
        while a >= 10*unit:
            unit,exponent = 10*unit,exponent+1
    D = 10**digits
    n = (D*a)//unit
    if n != (D*b)//unit:
        raise ArithmeticError("More precision needed for decimal digits")
    suffix = f'e{exponent:+d}' if science else ''
    return f'{n//D}.{n%D:0{digits}d}'+suffix


def row(d, extra=0):
    if d < 2:
        raise ValueError("Power must be at least 2")
    # Resolve the gap and its second-order correction as (log 2)**d decays.
    # Only the explicit interval tests are relied upon for correctness.
    steps = 222 + (108*d)//100 + extra
    bits = steps + 56
    unit = 1 << bits
    x = bracket(d,unit,steps)
    L = bracket(0,unit,steps)
    gap = L[0]-x[1], L[1]-x[0]
    decay = power(L,d,unit)
    if min(gap[0],decay[0])<=0:
        raise ArithmeticError("Insufficient resolution")
    norm = (unit*gap[0])//decay[1], ceil_div(unit*gap[1],decay[0])
    scaled = (unit//2 - norm[1], unit//2 - norm[0])
    if scaled[0] <= 0:
        raise ArithmeticError("Cannot separate normalized gap from 1/2")
    bend = (unit*scaled[0])//(d*decay[1]), ceil_div(unit*scaled[1],d*decay[0])
    return dict(degree=d,
                x=decimal_interval(x,unit,48),
                exp_x=decimal_interval(exponential(x,unit),unit,48),
                log2=decimal_interval(L,unit,48),
                gap=decimal_interval(gap,unit,24,True),
                normalized_gap=decimal_interval(norm,unit,24),
                correction=decimal_interval(bend,unit,24))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", type=int, nargs="*")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--extra",type=int,default=0)
    args=parser.parse_args()
    if args.extra<0:
        raise ValueError("Use a nonnegative bit increment")
    degrees=args.degrees or list(range(2,33))+[40,48,56,64,96,128,192,256,384,512,1024,2048]
    rows=[]
    for d in degrees:
        r=row(d,args.extra)
        print(d,r["x"],r["gap"],r["normalized_gap"],flush=True)
        rows.append(r)
    if args.output:
        args.output.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf8")
    print("Certified",len(rows),"rows including the gaps to log 2.")


if __name__=="__main__":
    main()
