"""Independent check of all forward and backward entries in digits.json.
Pure Python with integers, no floating point or interval library. Run
python integer_check.py with assertions enabled. The backward check
uses a series for the difference of logarithms to avoid cancellation.
"""
from pathlib import Path
import json
from math import isqrt

DATA = json.loads(Path(__file__).with_name("digits.json").read_text())
N = DATA["length"]
P = DATA["decimal_places"]
assert (N, P) == (256, 48)
BITS = 4*N + 256
D = 1 << BITS


def ceil_ratio(n, d):
    return -((-n) // d)


def exponential(interval):
    """Integer bounds for D exp(x), given integer bounds for D x."""
    a, b = interval
    assert 0 <= a <= b <= 4*D
    # Taylor series at y = x/64, so 0 <= y <= 1/16.
    # lo/D and hi/D enclose y^j/j!, and s/D and t/D enclose its partial sum.
    lo = hi = s = t = D
    for j in range(1, BITS//4 + 1):
        den = j * D * 64
        lo = lo*a // den
        hi = ceil_ratio(hi*b, den)
        s += lo
        t += hi
        if hi <= 1:
            # All subsequent terms together are <= (1/15) times this term.
            break
    # Even without the early break, the omitted tail in D units is
    # bounded by D (1/16)^(BITS/4+1) * 16/15 < 1.
    t += 1
    for _ in range(6):
        s, t = s*s // D, ceil_ratio(t*t, D)
    return s, t


def solve(linear):
    """Bracket r for linear=True or log 4 otherwise."""
    def residual(m):
        a, b = exponential((m, m))
        c = 2*D + m if linear else 4*D
        return a-c, b-c

    lo, hi = D, 2*D
    assert residual(lo)[1] < 0 and residual(hi)[0] > 0
    while lo+1 < hi:
        m = (lo+hi)//2
        a, b = residual(m)
        if a > 0:
            hi = m
        elif b < 0:
            lo = m
        else:
            # On [1,2], exp(x)-x-2 and exp(x)-4 have derivatives > 1.
            h = max(-a, b)
            return max(lo, m-h), min(hi, m+h)
    return lo, hi


def atan_inv(k):
    """Alternating arctangent series, outward rounding over powers of k."""
    lo, hi, power, j = 0, 0, k, 0
    while True:
        den = (2*j+1)*power
        if den >= D:
            return lo-1, hi+1
        a, b = D // den, ceil_ratio(D, den)
        if j % 2:
            lo, hi = lo-b, hi-a
        else:
            lo, hi = lo+a, hi+b
        power *= k*k
        j += 1


def pi_bounds():
    # Machin's formula. Four applications of the tangent addition formula
    # give tan(4 atan(1/5)) = 120/119. Subtracting atan(1/239) gives
    # tangent 1 at an angle in (0, pi/2).
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    return 16*a - 4*d, 16*b - 4*c


def initialize():
    a, b = isqrt(2*D*D), isqrt(5*D*D)
    return {
        "2": (2*D, 2*D),
        "2alt": (2*D, 2*D),
        "3/2": (3*D//2, 3*D//2),
        "phi": ((D+b)//2, ceil_ratio(D+b+1, 2)),
        "sqrt2": (a, a+1),
        "e": exponential((D, D)),
        "pi": pi_bounds(),
        "log4": solve(False),
    }


def compare(x, label):
    a, b = x
    assert a <= b and len(label.split(".")[1]) == P
    assert a*10**P//D == b*10**P//D == int(label.replace(".", ""))


def back_step(error, forward, digit):
    """Turn a tail error into the preceding error, scaled throughout by D.

    A is the full tail after the digit, plus digit+2. If the tail
    error is e, the preceding error is log(A)-log(A-e)=2 atanh(v),
    v=e/(2*A-e). The bounds below are monotone in e, antitone in A.
    """
    a,b = forward
    a += (2+digit)*D
    b += (2+digit)*D
    l,h = error
    assert 0 < l <= h < a
    L = l*D//(2*b-l)
    H = ceil_ratio(h*D,2*a-h)
    assert 0 <= L <= H and H*4 < D
    i,j = L,H
    u,v = L*L//D, ceil_ratio(H*H,D)
    lo,hi = 0,0
    den = 1
    while j > 1:
        lo += 2*i//den
        hi += ceil_ratio(2*j,den)
        den += 2
        i,j = i*u//D, ceil_ratio(j*v,D)
    # j/D bounds the next odd power. Even dropping all remaining
    # denominators, the omitted tail is at most 2*j/(1-1/16) < 3
    # in units of 1/D.
    return lo,hi+3


def compare_error(error,label):
    lo,hi = error
    s,e = label.split("e")
    assert len(s)==15 and s[0] != "0" and s[1]=="."
    exponent = int(e)
    assert exponent <= 0
    scale = 10**(13-exponent)
    assert 0 < lo <= hi
    assert lo*scale//D == hi*scale//D == int(s.replace(".",""))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O.")
    r, R = solve(True)
    compare((r, R), DATA["seed"])
    starts = initialize()
    assert set(DATA["records"]) == set(starts)
    n = 0
    for key, x in starts.items():
        record = DATA["records"][key]
        assert len(record["digits"]) == N and len(record["tails"]) == N+1
        compare(x, record["tails"][0])
        values=[x]
        for i, d in enumerate(record["digits"]):
            a, b = exponential(x)
            if key == "log4" and i == 0:
                assert a <= 4*D <= b
                a = b = 4*D  # exact identity exp(log 4) = 4
            if key == "2alt" and i == 0:
                assert d == 3
            else:
                assert (a-2*D-R)//D == d == (b-2*D-r)//D
            assert d >= 0
            x = a-(2+d)*D, b-(2+d)*D
            assert R < x[0] and x[1] < 4*D
            compare(x, record["tails"][i+1])
            values.append(x)
            n += 1
        assert len(record["cuts"])==N
        for length,cut in enumerate(record["cuts"],1):
            assert cut["n"]==length
            a,b=values[length]
            error=a-R,b-r
            for i in reversed(range(length)):
                error=back_step(error,values[i+1],record["digits"][i])
            compare_error(error,cut["error"])
            compare((values[0][0]-error[1],values[0][1]-error[0]),cut["value"])
        print("Checked all",N,"forward and backward cases for",key,flush=True)
    print("Fixed point scale uses", BITS, "bits after the binary point.")
    print("Checked", n, "digits, including one prescribed initial choice.")
    print("Matched the seed and", n+len(starts), "suffixes to", P, "decimal places.")
    print("Verified all",n,"backward readings to 48 decimal places and all their errors to 14 significant digits.")


if __name__ == "__main__":
    main()

