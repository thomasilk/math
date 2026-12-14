"""Finite prime readings using python-flint real and complex balls.

Each experiment fixes the dimension d, length m, step unit h and original
log scale t. The samples are at exp(t + h sum k_j pi^j). The prime sieve
is independent of the requested frequencies. No wave sum is used to
generate the prime data. A second calculation from a short list of
zero ordinates provides a numerical cross-check with a proved tail bound
conditional on RH. Nothing here tests a conjecture at infinitely many scales.
"""
from pathlib import Path
from bisect import bisect_left
from itertools import product
from math import isqrt, comb
from flint import acb, arb, ctx
import argparse, csv
if not __debug__:
    raise RuntimeError("Run without -O so that all checks are enabled.")

root = Path(__file__).parent

def coefficients(m,d):
    a=[1]
    for _ in range(d):
        b=[0]*(len(a)+m-1)
        for k,w in enumerate(a):
            for j in range(m):
                b[k+j]+=w
        a=b
    assert a==a[::-1] and sum(a)==m**d
    return a

def points(d,m,den):
    pi=arb.pi()
    powers=[pi**j for j in range(d+1)]
    a=coefficients(m,d)
    out=[]
    for ks in product(range(len(a)),repeat=d+1):
        wn=1
        for k in ks:wn*=a[k]
        factor=arb(wn)/m**(d*(d+1))
        t=sum(k*b for k,b in zip(ks,powers))/den
        x=t.exp()
        n=x.floor().unique_fmpz()
        assert n is not None, (t,x)
        out.append((ks,factor,t,x,int(n)))
    assert sum(row[1] for row in out).contains(1)
    return out

def primes(N):
    table=bytearray(b'\x01')*(N+1)
    table[:2]=bytes(2)
    for p in range(2,isqrt(N)+1):
        if table[p]:
            table[p*p::p]=bytes((N-p*p)//p+1)
    for p in range(2,N+1):
        if table[p]:yield p

def prime_prefix(cutoffs):
    n=len(cutoffs)
    N=cutoffs[-1]
    A=[arb(0) for _ in range(n)]
    B=[arb(0) for _ in range(n)]
    count=powers=0
    for p in primes(N):
        value=arb(p).log()
        count+=1
        q=p
        while q<=N:
            powers+=1
            j=bisect_left(cutoffs,q)
            A[j]+=value/q
            B[j]+=value
            q*=p
    print('cutoffs, largest x rounded down, primes, prime powers',n,N,count,powers)
    for j in range(1,n):
        A[j]+=A[j-1]
        B[j]+=B[j-1]
    return dict(zip(cutoffs,zip(A,B)))

def drift(x):
    y=1/x
    if x==1:
        J=1-arb.const_log2()
    else:
        J=1-(-y*y).log1p()/2-y.atanh()/y
    return ((2*arb.pi()).log()-J)/x.sqrt()

def corrected(row,prefix):
    ks,weight,t,x,n=row
    a,b=prefix[n]
    raw=x.sqrt()*(a-b/x-t+1+arb.const_euler())
    clean=raw-drift(x)
    assert clean.rad()<arb('1e-16'), (x,clean)
    if n==1 and x==1:
        assert clean.overlaps(2+arb.const_euler()-(4*arb.pi()).log())
    return clean

def evaluate(data,tau):
    v=sum(w*acb(0,-tau*t).exp()*clean for w,t,clean in data)
    return (tau*tau+arb(1)/4)*v

def pulse(m,t):
    return sum(acb(0,j*t).exp() for j in range(m))/m

def wave_estimate(d,m,den,tau,zeros):
    v=acb(0)
    for gamma in zeros:
        for u in (-gamma,gamma):
            W=acb(1)
            for j in range(d+1):
                W*=pulse(m,(u-tau)*arb.pi()**j/den)**d
            v+=W/(arb(1)/4+u*u)
    return v*(tau*tau+arb(1)/4)

def write_csv(name,header,rows):
    with open(root/name,'w',encoding='utf-8',newline='') as f:
        csv.writer(f).writerows([header]+rows)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--bits',type=int,default=128)
    parser.add_argument('--zeros',type=int,default=128)
    parser.add_argument('--no-write',action='store_true')
    args=parser.parse_args()
    ctx.prec=args.bits
    assert args.zeros>=5
    print('precision',ctx.prec,'initial zeta ordinates',args.zeros)
    specs=[(1,5,1),(2,2,2),(2,3,4),(3,2,10)]
    grids={spec:points(*spec) for spec in specs}
    ns=sorted({row[-1] for rows in grids.values() for row in rows})
    prefix=prime_prefix(ns)
    # A separate direct check at every small cutoff, by integer factorization.
    for n in ns:
        if n>1000:break
        a,b=arb(0),arb(0)
        for k in range(2,n+1):
            p=next((v for v in range(2,isqrt(k)+1) if k%v==0),k)
            r=k
            while r%p==0:r//=p
            if r==1:
                a+=arb(p).log()/k
                b+=arb(p).log()
        assert a.overlaps(prefix[n][0]) and b.overlaps(prefix[n][1])
    zeros=[z.imag for z in acb.zeta_zeros(1,args.zeros)]
    assert all(0<u<v for u,v in zip(zeros,zeros[1:]))
    tail=2+arb.const_euler()-(4*arb.pi()).log()-2*sum(
        1/(arb(1)/4+g*g) for g in zeros)
    assert tail>0
    print('remaining absolute coefficient mass under RH',tail.str(16))
    tests=[('zero '+str(j+1),zeros[j]) for j in range(5)]
    tests+=[('origin',arb(0)),('near miss',arb(14)),('midpoint',(zeros[0]+zeros[1])/2)]
    out=[];samples=[]
    for spec,rows in grids.items():
        d,m,den=spec
        data=[(w,t,corrected(row,prefix)) for row in rows for ks,w,t,x,n in (row,)]
        print('d m denominator',spec,'points',len(rows),'largest cutoff',rows[-1][-1])
        for (ks,w,t,x,n),(_,_,v) in zip(rows,data):
            samples.append([d,m,den,' '.join(map(str,ks)),n,w.str(18),t.str(18),v.str(18)])
        for label,tau in tests:
            estimate=evaluate(data,tau)
            est=estimate.real
            assert est.rad()<arb('1e-14')
            rounded=(est+arb(1)/2).floor().unique_fmpz()
            assert rounded is not None
            wave=wave_estimate(d,m,den,tau,zeros)
            allowance=tail*(arb(1)/4+tau*tau)
            assert abs(estimate-wave)<allowance
            out.append([d,m,den,label,tau.str(18),est.str(18),estimate.imag.str(18),
                        int(rounded),wave.real.str(18),allowance.str(18)])
            print(label,est.str(10),estimate.imag.str(10),int(rounded))
    if not args.no_write:
        write_csv('readings.csv',['d','m','1/h','target','tau','real','imaginary','nearest integer',
                                  'finite zero sum, real','conditional tail bound'],out)
        write_csv('primes.csv',['d','m','1/h','indices','floor(x)','weight','log x',
                                'corrected prime signal'],samples)
    print('all interval checks passed')

if __name__=='__main__':main()

