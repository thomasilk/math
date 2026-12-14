"""Recover the rooted-tree factors by exact coefficient arithmetic.
The last table uses the certified decimal intervals in series.json.
Run after series_integers.py. Requires only standard Python.
"""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json


def coefficients(n):
    # T=u exp(T), W=T/u, W'=WT'. Index a[k] is [u^k]T.
    a = [Q(0),Q(1)]
    for k in range(1,n):
        a.append(sum(j*a[j]*a[k+1-j] for j in range(1,k+1))/k)
    for k in range(1,n+1):
        t = a[k]*factorial(k)
        if t != k**(k-1):
            raise ArithmeticError(("Coefficient",k))
    return [int(a[k]*factorial(k)) for k in range(1,n+1)]


def bracket(s):
    # Here all cells are positive fixed-point truncations.
    if "e" in s or s.startswith("-"):
        raise ValueError(s)
    return Q(s), Q(s)+Q(1,10**len(s.split(".")[1]))


def recovered(t, places):
    rho0,rho1 = bracket(t["rho"])
    a0,a1 = bracket(t["A"])
    D = 10**places
    for row in t["rows"]:
        e0,e1 = bracket(row["third"])
        lo,hi = 6*rho0**2*e0/a1**3, 6*rho1**2*e1/a0**3
        z = int(lo*D)
        if z != int(hi*D):
            raise ArithmeticError(("Ambiguous digits",row["m"]))
        yield row["m"], f"{z//D}.{z%D:0{places}d}"


def main():
    ns = coefficients(128)
    print("First eight rooted counts", ns[:8])
    print("Verified all coefficients through degree", len(ns))
    table = json.loads(Path(__file__).with_name("series.json").read_text(encoding="utf8"))
    for t in table:
        print("Slope",t["slope"])
        for m,z in recovered(t,8):
            if m & (m-1) == 0:
                print(m,z)


if __name__ == "__main__":
    main()

