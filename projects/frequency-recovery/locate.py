"""Locate low zeta zeros using only prime powers and elementary functions.

Assumption for the mathematical interpretation: RH. No call to a zeta
function, table of zeros, or Dirichlet series analytic continuation is
used for these finite calculations. The script certifies a lower and an
upper count separately. See the accompanying note for the exact inequalities.
"""
from pathlib import Path
from math import comb,isqrt
from fractions import Fraction as Q
from array import array
import argparse, csv
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are enabled.")

root=Path(__file__).parent
centers=(14,21,25,30,33)
r=3
L=5
def number(x):
    return arb(x.numerator)/x.denominator

def J(t):
    if t==0:
        return 1-arb.const_log2()
    y=(-t).exp()
    return 1-(-y*y).log1p()/2-y.atanh()/y

def total():
    return 2+arb.const_euler()-(4*arb.pi()).log()

def sieve():
    n=int(arb(r*L).exp().floor().unique_fmpz())
    table=bytearray(b'\x01')*(n+1)
    table[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if table[p]:
            table[p*p::p]=bytes((n-p*p)//p+1)
    keys=array('I',[0])*(n+1)
    for p in range(2,n+1):
        if table[p]:
            u=p
            while u<=n:
                assert keys[u]==0
                keys[u]=p
                u*=p
    data=[(n,p) for n,p in enumerate(keys) if p]
    print('cutoff, #primes, #prime powers',n,sum(table),len(data),flush=True)
    return data

def coeff(m,k,r):
    degree=r*(m-1)-k
    return sum((-1)**i*comb(2*r,i)*comb(degree-i*m+2*r-1,2*r-1)
               for i in range(degree//m+1))

def kernel(m,data,r=3,L=5):
    # Pair the terms with shifts of opposite signs.
    A=B=arb(0)
    j=0
    check=0
    weight_total=m**(2*r)
    l2p=(2*arb.pi()).log()
    base=1+arb.const_euler()
    for k in range(r*(m-1)+1):
        t=arb(L*k)/m
        x=t.exp()
        n=x.floor().unique_fmpz()
        assert n is not None
        n=int(n)
        while j<len(data) and data[j][0]<=n:
            pk,p=data[j]
            term=arb(p).log()
            A+=term/pk
            B+=term
            j+=1
        z=x.sqrt()
        S=z*(A-B/x-t+base)-(l2p-J(t))/z
        if k==0:assert S.overlaps(total())
        mass=coeff(m,k,r)*(1 if k==0 else 2)
        assert mass>0 and S.rad()<arb('1e-15')
        check+=mass
        yield t, S*mass/weight_total
    assert check==weight_total
    print('m, positive lags, final cutoff, #powers used',m,k,n,j,flush=True)

def lower(data):
    Y=2**17
    m=2**18
    beta=Q(6,5)
    assert (Y+max(centers))*L < arb.pi()*m
    h=arb(2)/Y
    assert h<arb.const_log2()
    tail=2*(h+J(arb(0))-J(h))
    off=total()/(m*(L*number(beta)/(2*m)).sin())**(2*r)
    print('mass bound beyond Y',tail.str(16),'contribution inside Y',off.str(16),flush=True)
    B=[arb(0) for _ in centers]
    for t,b in kernel(m,data):
        for j,c in enumerate(centers):
            B[j]+=b*(t*c).cos()
    result=[]
    for c,v in zip(centers,B):
        print('lower',c,v.str(16),'must exceed',(off+tail).str(16),flush=True)
        assert v>off+tail
        result.append([c,c-beta,c+beta,v.str(20),off.str(20),tail.str(20)])
    return result

def upper(data):
    m=2048
    points=list(kernel(m,data))
    cache={}
    def B(v):
        if v not in cache:
            w=number(v)
            val=sum(S*(t*w).cos() for t,S in points)
            assert val.rad()<arb('1e-15')
            cache[v]=val
        return cache[v]
    # At a center v, every ordinate in [a,b] contributes at least
    # sinc(L * max(|v-a|,|v-b|)/2)^(2r) / (1/4 + b^2).
    def count(a,b,v):
        x=L*number(max(abs(a-v),abs(b-v)))/2
        assert x<arb.pi()
        return (arb(1)/4+number(b)**2)*B(v)/x.sinc()**(2*r)
    outside=[]
    undecided=[]
    def visit(a,b,v,level):
        for u in (v,v+Q(1,5),v-Q(1,5),v+Q(2,5),v-Q(2,5)):
            hi=count(a,b,u)
            if hi<1:
                outside.append([a,b,u,B(u).str(18),hi.str(18)])
                return
        if level==0:
            undecided.append((a,b))
        else:
            c=(a+b)/2
            visit(a,c,v,level-1)
            visit(c,b,v,level-1)
    for j in range(175):
        visit(Q(j,5),Q(j+1,5),Q(2*j+1,10),14)
    # Verify a gapless partition by disjoint interiors, with closed endpoints.
    prev=Q(0)
    for a,b in sorted([(z[0],z[1]) for z in outside]+undecided):
        assert a==prev and b>a
        prev=b
    assert prev==35
    print('upper computation used',len(cache),'measurements, excluded',len(outside),
          'cells, retained',len(undecided),flush=True)
    for c in centers:
        group=[(a,b) for a,b in undecided if c-Q(6,5)<a<b<c+Q(6,5)]
        assert group
        l=group[0][0];u=group[-1][1]
        print('possible',c,float(l),float(u),'width',float(u-l),
              'upper',count(l,u,(l+u)/2).str(12),flush=True)
    assert all(any(c-Q(6,5)<a<b<c+Q(6,5) for c in centers) for a,b in undecided)
    inside=[]
    for c in centers:
        group=[(a,b) for a,b in undecided if c-Q(6,5)<a<b<c+Q(6,5)]
        l=group[0][0];u=group[-1][1]
        v=(l+u)/2
        hi=count(l,u,v)
        assert hi<2
        inside.append([c,l,u,v,B(v).str(20),hi.str(20)])
    return outside,inside

def refine(data,coarse):
    # A sixth power of a box average before taking pair differences.
    # This keeps the maximum scale below exp(15). Two flanking
    # measurements per cluster give tight upper bounds on either side.
    m=2**17
    def lag(row):return (row[1]+row[2])/2
    flanks=[lag(row)+h for row in coarse for h in (Q(-1,4),Q(1,4))]
    freq=list(map(number,flanks))
    B=[arb(0) for _ in flanks]
    for t,b in kernel(m,data,6,arb(5)/2):
        for i,v in enumerate(freq):
            B[i]+=b*(t*v).cos()
    assert all(v.rad()<arb('1e-15') for v in B)
    excluded=[];result=[]
    for j,(center,left,right,*_) in enumerate(coarse):
        remain=[]
        def visit(a,b,n):
            for i in [2*j,2*j+1]:
                v=flanks[i]
                x=arb(5)*number(max(abs(a-v),abs(b-v)))/4
                assert x<arb.pi()
                hi=(arb(1)/4+number(b)**2)*B[i]/x.sinc()**12
                if hi<1:
                    excluded.append([center,a,b,v,B[i].str(21),hi.str(21)])
                    return
            if n==0:
                remain.append((a,b))
                return
            z=(a+b)/2
            visit(a,z,n-1)
            visit(z,b,n-1)
        visit(left,right,18)
        prev=left
        for a,b in sorted([(z[1],z[2]) for z in excluded if z[0]==center]+remain):
            assert a==prev and b>a
            prev=b
        assert prev==right and remain
        l=remain[0][0];u=remain[-1][1]
        print('refined',center,float(l),float(u),'width',float(u-l),flush=True)
        result.append([center,l,u,number(l).str(23),number(u).str(23)])
    return excluded,result

def write(name,header,rows):
    with open(root/name,'w',encoding='utf-8',newline='') as f:
        csv.writer(f).writerows([header]+rows)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--bits',type=int,default=128)
    parser.add_argument('--only',choices=['upper','lower'])
    parser.add_argument('--no-write',action='store_true')
    args=parser.parse_args()
    ctx.prec=args.bits
    print('precision',ctx.prec)
    data=sieve()
    if args.only!='lower':
        out,inc=upper(data)
        if not args.no_write:
            write('excluded.csv',['left','right','v','B','upper count'],out)
            write('possible.csv',['center','left','right','v','B','upper count'],inc)
    if args.only!='upper':
        low=lower(data)
        if not args.no_write:
            write('existence.csv',['v','left','right','B','middle bound','tail bound'],low)
    if args.only is None:
        discarded,final=refine(data,inc)
        if not args.no_write:
            write('finer-exclusions.csv',['center','left','right','v','B','upper count'],discarded)
            write('intervals.csv',['center','rational lower','rational upper','lower','upper'],final)
    print('all requested interval tests passed')

