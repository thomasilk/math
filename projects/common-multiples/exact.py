"""Direct small-product checks. Python >= 3.11, no external packages."""
from pathlib import Path
from math import lcm, prod
from decimal import Decimal as D, localcontext
import csv

root = Path(__file__).parent
def read_table():
    with (root/"staircase.csv").open() as f:
        rows = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
    assert len(rows)==32768 and all(n==i and 0<=b-a<=2
                                    for i,(n,a,b) in enumerate(rows,1))
    return rows

def direct(limit=64):
    ls=[1]
    for k in range(1,limit**2+1):
        ls.append(lcm(ls[-1],k))
    for n in range(1,limit+1):
        yield n,prod(ls[n**3//j] for j in range(n,2*n+1))

def check():
    rows=read_table()
    with localcontext() as c:
        c.prec=64
        log2=D(2).ln()
        for n,p in direct():
            # These comparisons are on integers alone.
            assert (p<2**(n**3)) == (n<=3)
            assert (p>2**(n**3)) == (n>=4)
            assert (p**6>2**(6*n**3+n*n)) == (n>=5)
            if n==4:
                assert p==106571276434022400000
                fourth=p
                assert p**6<2**(6*n**3+n*n)
            if n>=5:
                assert fourth**(n*n)*2**(16*n**3)<p**16*2**(64*n*n)
            # Independent numerical comparison of logarithms, using Decimal.
            _,a,b=rows[n-1]
            value=(D(p).ln()-n**3*log2)/n**2
            assert a<=value*10**10<=b
            if n<=6:
                print(f"{n:2d}  {value/log2:.12f} bits per n²   P = {p}")
    print("Integers through 64 and Decimal checks passed.")
    assert all(a>0 for n,a,b in rows[3:])
    assert all(a>1_160_000_000 for n,a,b in rows[4:])
    for n0 in (4,5,64,256,1024,4096,16384):
        part=rows[n0-1:]
        n,lo,_=min(part,key=lambda t:t[1])
        m,_,hi=max(part,key=lambda t:t[2])
        print(f"From {n0:5d}   {lo/1e10:.10f} at {n}   to {hi/1e10:.10f} at {m}")
    print("Maximum enclosure width", max(b-a for _,a,b in rows), "unit(s) of 1e-10")
if __name__=="__main__":
    check()

