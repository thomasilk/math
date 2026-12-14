"""Independent spot checks via multiplicities, requiring extended np.longdouble.

Uses no prime list or lookup table from the C++ routine. The inequalities in
the Lean project do not depend on either numerical calculation.
"""
from math import isqrt
import numpy as np
from exact import read_table

SAMPLES=sorted({n for n in (1,2,3,4,5,6,9,63,64,65,78,100,570,5842,8263,
                             22394,31709,32767,32768)} | {2**e for e in range(15)})
D=np.longdouble
def odd_primes(bound):
    """Sieve odd numbers in [3,bound] then yield chunks, plus 2 separately."""
    root=isqrt(bound)
    div=[]
    for p in range(3,root+1,2):
        if all(p%d for d in div if d*d<=p):
            div.append(p)
    yield np.array([2],dtype=np.int64)
    stride=1<<22
    for a in range(3,bound+1,stride):
        b=min(a+stride-2,bound)
        keep=np.ones((b-a)//2+1,dtype=bool)
        for p in div:
            if p*p>b:
                break
            start=max(p*p,a+(-a)%p)
            if start%2==0:
                start+=p
            keep[(start-a)//2::p]=False
        yield a+2*np.flatnonzero(keep)

def main():
    if np.finfo(D).eps>2**-63:
        raise SystemExit("Use a platform with an extended-precision long double.")
    top=max(SAMPLES)**2
    table=read_table()
    sums={n:[] for n in SAMPLES}
    nprimes=0
    for p in odd_primes(top):
        if len(p)==0:
            continue
        nprimes+=len(p)
        logs=np.log(p.astype(D))
        power=p
        while len(power):
            for n in reversed(SAMPLES):
                j=power.searchsorted(n*n,side="right")
                if j==0:
                    break
                # Multiplicity of p**exponent across all factors.
                w=np.minimum(n+1,n**3//power[:j]-n+1)
                sums[n].append(np.sum(w*logs[:j],dtype=D))
            # Ordered powers stay ordered. Division avoids 64-bit overflow.
            keep=power<=top//p[:len(power)]
            power=power[keep]*p[:len(power)][keep]
    print("prime count through",top,"=",nprimes)
    log2=np.log(D(2))
    biggest=D(0)
    for n in SAMPLES:
        # Sum small contributions first.
        y=np.sum(np.sort(np.array(sums[n],dtype=D)),dtype=D)/n**2-n*log2
        _,a,b=table[n-1]
        print(f"{n:5}   {y:.13f}   [{a/1e10:.10f}, {b/1e10:.10f}]")
        assert a<=y*10**10<=b
        biggest=max(biggest,abs(y-D(a+b)/(2*10**10)))
    print("Maximum distance to midpoint",biggest)
    print("All",len(SAMPLES),"multiplicity checks passed.")
if __name__=="__main__":
    main()

