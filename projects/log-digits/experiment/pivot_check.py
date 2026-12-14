"""Check the data in Depth.html and every available size of perturbation.

Only Python's standard library is used. Run integer_check.py first for
the certified digits, 48-place tail bounds and 48-place lower bound on r.
For these new data we use integer interval arithmetic, a positive Taylor
series, and monotonicity of exp to check *all* logarithms by substitution.
"""
import json
from math import isqrt
from pathlib import Path
import integer_check as ar

assert __debug__
data = json.loads(Path(__file__).with_name("pivots.json").read_text())
assert data["width"] == 740 and data["depth"] == 12
T = 10**740
D = ar.D = 1 << 3200
ar.BITS = 3200
exp, ceil = ar.exponential, ar.ceil_ratio


def mark(pair, key):
    l, h = pair
    assert h >= l and l*T//D == h*T//D == int(key)


def below(t, scale=T):
    return t*D//scale


def above(t, scale=T):
    return ceil(t*D,scale)


def log_check(key, target, scale=T):
    # Verify t/scale < log(w) < (t+1)/scale throughout the input interval.
    t = int(key)
    l, h = below(t,scale), above(t+1,scale)
    f, g = above(t,scale), below(t+1,scale)
    assert exp((f,f))[1] < target[0] <= target[1] < exp((g,g))[0]
    return l, h


def check():
    path = ar.DATA["records"]["2"]
    assert data["digits"] == "".join(map(str,path["digits"]))
    def read(s):
        assert len(s.split(".")[1]) == 48
        return int(s.replace(".",""))
    min_margin = min(read(ar.DATA["seed"])+10**48-read(s)-1 for s in path["tails"])
    assert min_margin > 9*10**45
    print("The certified upper margins for 2 at positions 0 through 256 exceed 0.009.")
    assert len(data["tails"]) == len(data["pivots"]) == 13
    assert len(data["guards"]) == 14
    u, v = 2*D, 2*D
    for p, t in enumerate(data["tails"]):
        mark((u,v),t)
        l,h = exp((u,v))
        sub = (int(data["digits"][p])+2)*D
        u,v = l-sub,h-sub
    r = isqrt(2*D*D)
    el,eh = (3*D+r)//4,ceil(3*D+r+1,4)
    a,b = (4*D)//3,ceil(4*D,3)
    assert str(4*10**800//3) == data["guards"][0]
    for j,row in enumerate(data["pivots"]):
        u,v = a*el//D,ceil(b*eh,D)
        mark((u,v),row["equal"])
        a,b = log_check(data["guards"][j+1],(a+2*D,b+2*D),10**(800-3*(j+1)))
        mark((u+a-D,v+b-D),row["adjacent"])
        c,d = exp((u,v))
        mark((D+c//8,D+ceil(d,8)),row["odd"])
        log_check(row["separated"],(c+D,d+D))
        assert all(T < int(t) < 2*T-1 for t in row.values())
    print("Independent integer check passed for 13 tails, 14 auxiliary values and 52 pivots.")


def kinds(d,b):
    j = b//2
    yield d-(b+1)//2, j, "adjacent" if b%2 else "equal"
    if b%2 == 0 and 0 < b < 2*d:
        yield d-j-1, j-1, "separated"
    if d > 0 and b == 2*d:
        yield 0,d-1,"odd"


def verify_ratios():
    cases, scales = 0, 0
    for d in range(13):
        for b in range(2*d+1):
            for p,j,kind in kinds(d,b):
                cases += 1
                x = int(data["tails"][p])
                y = int(data["pivots"][j][kind])
                assert 0 <= p <= d and 0 <= j <= d
                for k in range(48):
                    if kind == "odd":
                        half = 2*(j+k)+1
                    elif k<=p:
                        half = 2*(d-k)
                    else:
                        half = 2*(j+k-p-1)+1
                    assert (half+1)//2 == max(d-k,k+b-d)
                # For N=0..256 and L=1..64, s=L+2*max(N,p)+8 ranges
                # from 9+2p to 584 inclusive. Each overlapping interval
                # contains 64 consecutive integers with start increment 2.
                for s in range(9+2*p,585):
                    B = 10**s
                    n = B*(x+1)//y+2
                    assert n>0 and T < n*y-B*(x+1) <= n*(y+1)-B*x < 5*T
                    scales += 1
    assert cases == 247
    for p in range(13):
        for m in range(p,257):
            assert 5*16**m*1000 < 9*10**(9+2*m)
            assert 5 < 10**(2*m+8)*2**p
    print(cases, "distinct stage profiles and",scales,"integer ratio bounds checked.")
    print("All",cases*257*64,"settings covered, including empty prefixes and 64 decimal places.")


if __name__ == "__main__":
    check()
    verify_ratios()

