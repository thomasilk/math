"""Check every first differing digit with Arb. Requires python-flint 0.9.0.

The browser uses only integer enclosures and a Taylor series. Here we
reconstruct the exact expressions and enclose every successive difference
with Arb expm1, including the hundreds of steps at very small distances.
"""
import hashlib
from pathlib import Path
import json
import flint
from flint import arb,ctx
from pivot_check import data,kinds


def constants():
    ctx.prec = 6000
    digits = list(map(int,json.loads(Path(__file__).with_name('forward.json').read_text())["digits"]))
    seed = int(json.loads(Path(__file__).with_name("digits.json").read_text())["seed"].replace(".",""))
    r = arb(2*seed+1,1)/(2*10**48)
    x = [arb(2)]
    C, rem = [], []
    for k in digits:
        c = x[-1].exp()
        C.append(c)
        t = c-2-k
        x.append(t)
        assert 0 < t-r < 1
        rem.append(t-r)
    lam = (3+arb(2).sqrt())/4
    pivots = []
    a = arb(4)/3
    for j in range(13):
        u = lam*a
        a = (a+2).log()
        pivots.append(dict(equal=u, adjacent=u-1+a, separated=(u.exp()+1).log(), odd=1+u.exp()/8))
    ctx.prec = 192
    return digits,x,pivots, [c+0 for c in C], [z+0 for z in rem]


def run():
    assert __debug__
    print("Arb via python-flint",flint.__version__,flush=True)
    digits,x,pivots,C,rem = constants()
    digest, tests, longest, shortest = hashlib.sha256(),0,0,10**9
    for d in range(13):
        for b in range(2*d+1):
            for p,j,kind in kinds(d,b):
                u = int(data["pivots"][j][kind])
                t = int(data["tails"][p])
                for s in range(9+2*p,585):
                    den = 10**s
                    num = den*(t+1)//u+2
                    ctx.prec = 3500
                    gap = pivots[j][kind]*num/den-x[p]
                    assert 1 < den*gap < 5
                    ctx.prec = 192
                    gap += 0
                    for k in range(p,len(C)):
                        gap = C[k]*gap.expm1()
                        a = rem[k]+gap
                        if a<1:
                            continue
                        lift = a.floor().unique_fmpz()
                        assert lift is not None and 0 < lift <= 5
                        old,new = digits[k],digits[k]+int(lift)
                        assert old < new <= 5
                        assert k >= min((s-9)//2,256)
                        row = f"{d},{b},{kind},{p},{s},{k},{old},{new}\n"
                        digest.update(row.encode())
                        tests += 1
                        longest = max(longest,k)
                        shortest = min(shortest,k)
                        break
                    else:
                        raise ArithmeticError("A longer orbit is needed.")
        print("Depth",d,"through",tests,"ratios.",flush=True)
    assert tests == 140532
    print("Shortest and longest common prefixes",shortest,longest)
    print("SHA-256 of comparison rows",digest.hexdigest())


if __name__ == "__main__":
    run()

