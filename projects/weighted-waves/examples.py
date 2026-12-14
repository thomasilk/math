"""Verify the six brackets in the tetrahedron example with rational arithmetic.

Python 3.11+ with only the standard library. Run with python3 examples.py.
The digits were suggested by mpmath's besseljzero. Their certification here
uses only a Taylor remainder bound and the real recurrence in WaveOsc.lean.
"""
from fractions import Fraction
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")

LEFT = (
    "42.387913568131919855",
    "40.767115821406804761",
    "42.269514977781161512",
    "40.594189653421178751",
    "42.054416412826826073",
    "40.318892509226400559",
)
WIDTH = Fraction(1, 10**18)
DEGREE = 192


def trig(t):
    """Return sine and cosine polynomial values with an absolute error bound.

    Every derivative of sine or cosine has absolute value at most one.
    Including powers through degree N gives error at most t^(N+1)/(N+1)!.
    """
    assert 0 < t < 43
    s, c, term = Fraction(0), Fraction(0), Fraction(1)
    for j in range(DEGREE + 1):
        a = term if j % 4 < 2 else -term
        if j % 2:
            s += a
        else:
            c += a
        term *= t / (j + 1)
    assert term == t**(DEGREE + 1) / factorial(DEGREE + 1)
    assert 0 < term < Fraction(1, 10**40)
    return s, c, term


def pair(n, t):
    """Coefficients of sin(t) and cos(t) for osc(n,t)."""
    prev, curr = (1, 0), (2, -2*t)
    if n == 0:
        return prev
    for j in range(n - 1):
        prev, curr = curr, tuple(
            (4*j+6)*b - 4*t*t*a for a, b in zip(prev, curr, strict=True))
    return curr


def sign(n, t):
    s, c, err = trig(t)
    a, b = pair(n, t)
    value = a*s + b*c
    radius = (abs(a) + abs(b))*err
    assert abs(value) > radius
    return "+" if value > 0 else "-"


def brackets():
    assert len(set(LEFT)) == 6
    for k, text in enumerate(LEFT):
        x = Fraction(text)
        y = x + WIDTH
        assert Fraction("40.3") < x < y < Fraction("42.4")
        assert 1600 < x*x < y*y < 1799
        signs = sign(k+1, x) + sign(k+1, y)
        assert signs in ("+-", "-+")
        print(f"k = {k}, n = {k+1}, left {text}, width 10^-18, signs {signs}")
    for i, x in enumerate(LEFT):
        for y in LEFT[:i]:
            assert abs(Fraction(x)-Fraction(y)) > WIDTH
    # In WaveLift.rounded take w = 0, a = 800, h = 199, card = 4.
    assert 2*800 == 1600 and 2*800+199 == 1799 and 4*199 <= 800
    print("Every interval lies inside the squared-distance window (1600, 1799).")


def gram_check():
    """An additional finite check for every assignment, including ties.

    The labeled edges are AB, AC, AD, BC, BD, CD. Only integer bounds
    are used. Build the twice-Gram matrix based at A. For each of the
    first three edges i, the diagonal is 2*d_i^2. The off-diagonals
    d_i^2+d_j^2-d_ij^2 lie strictly between 1401 and 1998.
    A positive leading minor of each order proves positive definiteness.
    """
    den = 10**18
    scaled = [int(Fraction(x)*den) for x in LEFT]
    assert all(Fraction(n, den) == Fraction(x)
               for n, x in zip(scaled, LEFT, strict=True))
    bounds = [(n*n, (n+1)**2) for n in scaled]
    count = 0
    minimum = None
    for p, q, r, s, t, u in product(bounds, repeat=6):
        def edge(i, j, k):
            return i[0]+j[0]-k[1], i[1]+j[1]-k[0]

        a, A = 2*p[0], 2*p[1]
        b, B = 2*q[0], 2*q[1]
        c, C = 2*r[0], 2*r[1]
        x, X = edge(p, q, s)
        y, Y = edge(p, r, t)
        z, Z = edge(q, r, u)
        assert min(x, y, z) > 1401*den**2 and max(X, Y, Z) < 1998*den**2
        assert a > 0 and a*b-X*X > 0
        lower = a*b*c + 2*x*y*z - A*Z*Z - B*Y*Y - C*X*X
        assert lower > 0
        count += 1
        minimum = min(lower, minimum) if minimum is not None else lower
    assert count == 46656
    print(f"Positive leading minors in all {count} labeled assignments.")
    print("The determinant of twice the Gram matrix exceeds", minimum // den**6)


if __name__ == "__main__":
    brackets()
    gram_check()
