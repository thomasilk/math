"""Verify brackets.json and all 816 cells in series.json, with integers.

This file imports no code from the generator. It uses a different
expansion. In the power series in x, the coefficient of x^s is
sum(1/k! for k dividing s with s/k <= m), or all divisors at infinity.
Horner evaluation supplies F, F' and F'' directly. Every division in an
interval calculation rounds outwards. Run with ordinary Python 3.11+.
"""
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).parent


def ceil(n, d):
    return -((-n)//d)


class Box:
    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        if self.lo > self.hi:
            raise ArithmeticError("Inverted interval")

    def __add__(self, b):
        return Box(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return Box(self.lo-b.hi, self.hi-b.lo)

    def __mul__(self, b):
        v = [x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Box(min(v)//U, ceil(max(v),U))

    def __truediv__(self, b):
        if b.lo <= 0:
            raise ArithmeticError("Nonpositive denominator")
        xy = [(U*x,y) for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Box(min(x//y for x,y in xy), max(ceil(x,y) for x,y in xy))

    def __pow__(self,n):
        if n < 0:
            raise ValueError(n)
        z, t = num(1), self
        while n:
            if n%2:
                z = z*t
            n //= 2
            if n:
                t = t*t
        return z

    def at_scale(self, previous):
        return Box(self.lo*U//previous, ceil(self.hi*U, previous))


def num(k):
    q = Fraction(k)*U
    return Box(q.numerator//q.denominator, ceil(q.numerator,q.denominator))


def cell(x, s, digits, sci=False):
    a, sep, b = s.partition("e")
    if bool(sep) != sci or len(a.split('.')[1]) != digits:
        raise ValueError(s)
    t = Fraction(s)
    digit = Fraction(10)**((int(b) if b else 0)-digits)
    lo,hi = (t, t+digit) if t>0 else (t-digit, t)
    if not (lo*U < x.lo <= x.hi < hi*U):
        raise ArithmeticError(("Decimal cell",s))


def exp_box(x):
    if not 0 <= x.lo <= x.hi <= U:
        raise ArithmeticError("Argument outside [0,1]")
    y = t = num(1)
    k = 0
    while True:
        k += 1
        t = (t*x)/num(k)
        y = y+t
        if t.hi <= 1:
            # Each next term is at most half the preceding term.
            return Box(y.lo,y.hi+t.hi)


def coefficients(N,m):
    """Store lower endpoints. K+2 units suffice for all rounding errors
    and for the infinite Taylor tail at each individual coefficient.
    """
    c = [0]*(N+1)
    k = fact = 1
    while fact <= U and k <= N:
        t = U//fact
        last = N if m == 0 else min(k*m,N)
        for j in range(k,last+1,k):
            c[j] += t
        k += 1
        fact *= k
    return c,k+2


def horner(x, cs, err, upper, derivatives=False):
    # Differentiate the Horner recurrence twice. Coefficients and
    # arguments are nonnegative. The final extra unit covers the tail.
    z = d = j = 0
    for i in range(len(cs)-1,-1,-1):
        if upper:
            if derivatives:
                j = ceil(j*x,U)+2*d
                d = ceil(d*x,U)+z
            z = ceil(z*x,U)+cs[i]+(err if i else 0)
        else:
            if derivatives:
                j = j*x//U+2*d
                d = d*x//U+z
            z = z*x//U+cs[i]
    return z+upper, d+upper, j+upper


def verify(key, slope, m, bits):
    if key["bits"] != bits or not 0 < bits < P:
        raise ValueError("Precision")
    k = int(key["floor_hex"],16)
    x = Box(k << (P-bits), (k+1) << (P-bits))
    if not (0 < x.lo and 4*x.hi < 3*U):
        raise ArithmeticError("Boundary")
    # All x^s coefficients are < e-1 < 2. For s=N+1+i,
    # s^2 <= (N+1)^2*(i+1)^2. The three series tails are at most
    # 224*(N+1)^2*x^(N-1), since sum((i+1)^2*(3/4)^i) = 112.
    t = next(t for t in (1,2,3) if 2*x.hi**t <= U**t)
    N = 1 + t*(P+72)
    if 224*(N+1)**2 >= 1 << 72:
        raise ArithmeticError("Tail")
    cs, err = coefficients(N,m)
    left = horner(x.lo,cs,err,True)[0]
    right = horner(x.hi,cs,err,False)[0]
    r = num(slope)
    if not (left < (num(1)+r*Box(x.lo)).lo and right > (num(1)+r*Box(x.hi)).hi):
        raise ArithmeticError((slope,m,"Endpoint signs"))
    if m:
        return x
    _,d,j = horner(x.lo,cs,err,False,True)
    _,e,h = horner(x.hi,cs,err,True,True)
    return x, Box(d,e)-r, Box(j,h)


def check_family(t,k,extra):
    global P,U
    r = t["slope"]
    N = 340+5*(1024+1)+64
    P = N+96+extra
    U = 1<<P
    rho, d, j = verify(k["limit"],r,0,N)
    a = num(1)/((num(1)-rho)*d)
    b = a*a/rho
    c = (num(1)/(num(2)*(num(1)-rho*rho))+a/((num(1)-rho)**2)-j*a*a/num(2))/d
    z = num(3)*(a**3)/(num(2)*(rho**2))
    cell(rho,t["rho"],48)
    for key,val in zip(("D","A","B","C","third_limit"),(d,a,b,c,z)):
        cell(val,t[key],36)
    top = U
    sizes = list(range(2,25))+[32,40,48,64,96,128,192,256,512,1024]
    for m,row,cert in zip(sizes,t["rows"],k["roots"],strict=True):
        if row["m"] != m or cert["m"] != m:
            raise ValueError(m)
        n = 340+5*(m+1)
        P = n+96+extra
        U = 1<<P
        v,a0,b0,c0 = (u.at_scale(top) for u in (rho,a,b,c))
        x = verify(cert,r,m,n)
        p = num(m+1)
        q = v**(m+1)
        gap = x-v
        if gap.lo <= 0:
            raise ArithmeticError("Gap")
        ratio = gap/q
        second = (ratio-a0)/(p*q)
        third = (ratio-a0-(b0*p+c0)*q)/((p*q)**2)
        cell(x,row["x"],48)
        cell(exp_box(x),row["exp_x"],48)
        cell(gap,row["gap"],24,True)
        cell(ratio,row["ratio"],24)
        cell(second,row["second"],24)
        cell(third,row["third"],24)
    print("Slope",r,"checked",len(sizes),"roots, the limit and all decimal cells.",flush=True)


def main():
    rows = json.loads((HERE/"series.json").read_text(encoding="utf8"))
    certs = json.loads((HERE/"brackets.json").read_text(encoding="utf8"))
    for extra in (0,128):
        for r, family, key in zip(("-1","0","1/2","1"),rows,certs,strict=True):
            if family["slope"] != r or key["slope"] != r:
                raise ValueError(r)
            check_family(family,key,extra)
        print("Checked 136 brackets and 816 decimal cells at extra bits",extra,flush=True)


if __name__ == "__main__":
    main()

