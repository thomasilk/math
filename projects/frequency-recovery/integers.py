"""Recompute the finite prime certificate with integers and fractions.

No external libraries, floating point, tables of zeros or special functions.
The CSV files identify the measurement frequencies, the intervals and their
cover. This script recomputes every B(v) and checks containment in every
printed ball. Run audit.py as well for the interval implications.
"""
from array import array
from fractions import Fraction as Q
from pathlib import Path
from math import comb, factorial
from csv import DictReader
import re

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are enabled.")

directory=Path(__file__).parent
P=192
U=1<<P  # Every reported pair (a,b) encloses its quantity in [a/U,b/U].
GAP=Q(5,2**18)

def ceil(a,b):
    return -((-a)//b)

def scaled(x,y):
    assert x<=y
    return (U*x).__floor__(),(U*y).__ceil__()

def log_series(a,b,pre):
    # 2 atanh(a/b), 0 <= a/b <= 1/d. Outward-rounded positive terms.
    n,d=(70,3) if pre else (10,2048)
    assert 0<=a and a*d<=b
    u=(a*U)//b
    v=u+1
    z=u*u>>P
    w=(v*v+U-1)>>P
    l=h=0
    for j in range(1,2*n,2):
        l+=u//j
        h+=(v+j-1)//j
        u=u*z>>P
        v=(v*w+U-1)>>P
    # 2 sum_{k=n}^infty (a/b)^(2k+1)/(2k+1) < 1/U.
    return 2*l,2*h+1

for _n,_d in [(70,3),(10,2048)]:
    assert 2*U*_d**2 < (2*_n+1)*_d**(2*_n+1)*(_d**2-1)

log2=log_series(1,3,True)
tab=[log_series(j-1024,j+1024,True) for j in range(1024,2048)]

def logarithm(a):
    # log(a/U) by a power of two, a table of rational arguments and
    # one small residual. The table itself is proved by the long series.
    assert a>0
    k=a.bit_length()-1
    c=a<<10
    j=c>>k
    b=j<<k
    lo,hi=tab[j-1024]
    l,h=log_series(c-b,c+b,False)
    k-=P
    d,e=log2 if k>=0 else log2[::-1]
    return lo+l+k*d,hi+h+k*e

def log_interval(a,b):
    # log(b/a) <= (b-a)/a
    assert 0<a<=b
    l,h=logarithm(a)
    return l,h+ceil((b-a)*U,a)

def xlog(a,b):
    l,h=log_interval(a,b)
    return min(a*l,b*l)>>P,ceil(max(a*h,b*h),U)

def gamma():
    # Euler-Maclaurin for H_n - log n. The absolute remainder after
    # the p-th correction is bounded by |B_(2p)|/(2p n^(2p)).
    n,p=256,12
    b=[Q(1)]
    for k in range(1,2*p+1):
        b.append(-sum(comb(k+1,j)*a for j,a in enumerate(b))/(k+1))
    assert b[2]==Q(1,6) and b[-1]==Q(-236364091,2730)
    z=sum(Q(1,j) for j in range(1,n+1))-Q(1,2*n)
    z+=sum(b[2*k]/(2*k*n**(2*k)) for k in range(1,p+1))
    e=abs(b[2*p])/(2*p*n**(2*p))
    l,h=scaled(z-e,z+e)
    u,v=logarithm(n*U)
    return l-v,h-u

def atan(d):
    # tan^-1(1/d) by the alternating series.
    a=sum(Q((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(50))
    return a,a+Q(1,101*d**101)

def log_two_pi():
    p,q=atan(5)
    a,b=atan(239)
    l,h=scaled(32*p-8*b,32*q-8*a)
    return log_interval(l,h)

def exponential_step():
    # e^(GAP/2), the first omitted term times 2 bounds the tail.
    a=GAP/2
    assert 0<a<Q(1,2)
    s=sum(a**k/factorial(k) for k in range(19))
    return scaled(s,s+2*a**19/factorial(19))

def cosine_step(x):
    assert abs(x)<Q(1,10)
    s=sum((-x*x)**k/factorial(2*k) for k in range(20))
    l,h=scaled(s,s+x**40/factorial(40))
    assert h-l<=2
    return (h+l)//2  # error at most 1/U

def prime_powers(limit):
    # Record the largest prime divisor of every integer. Strip it and
    # check whether any other prime is present.
    largest=array('I',[0])*(limit+1)
    for p in range(2,limit+1):
        if largest[p]==0:
            for n in range(p,limit+1,p):
                largest[n]=p
    for n in range(2,limit+1):
        p=largest[n]
        r=n
        while r%p==0:
            r//=p
        if r==1:
            yield n,p
    yield limit+1,0

def signal(length):
    gl,gh=gamma()
    pl,ph=log_two_pi()
    mult_l,mult_h=exponential_step()
    assert (GAP*U).denominator==1
    unit=int(GAP*U)
    zl=zh=U
    limit=3_269_017
    powers=prime_powers(limit)
    n,p=next(powers)
    al=ah=bl=bh=count=0
    for k in range(length+1):
        # z=sqrt(x) and x=e^t. S = z(A-t+1+gamma) - (B+log(2pi)-J)/z.
        xl=zl*zl>>P
        xh=ceil(zh*zh,U)
        t=k*unit
        top=xl>>P
        assert top==xh>>P and top<=limit
        while n<=top:
            a,b=logarithm(p*U)
            al+=a//n
            ah+=ceil(b,n)
            bl+=a
            bh+=b
            count+=1
            n,p=next(powers)
        if k==0:
            jl,jh=U-log2[1],U-log2[0]
        else:
            a,b=xlog(xl-U,xh-U)
            c,d=xlog(xl+U,xh+U)
            jl=U+t+(a-d)//2
            jh=U+t+ceil(b-c,2)
        a,b=al-t+U+gl,ah-t+U+gh
        c,d=bl+pl-jh,bh+ph-jl
        assert c>=0
        low=(min(zl*a,zh*a)>>P)-ceil(U*d,zl)
        high=ceil(max(zl*b,zh*b),U)-(U*c)//zh
        assert -U<=low<=high<=U
        yield low,high
        zl=zl*mult_l>>P
        zh=ceil(zh*mult_h,U)
    print('final lag index',length,'last integer cutoff',top,'prime powers',count,flush=True)

def coefficients(m,r):
    # First half of (1+z+...+z^(m-1))^(2r) via 2r sliding sums.
    n=r*(m-1)
    a=[1]+[0]*n
    for _ in range(2*r):
        total=0
        for j in range(n+1):
            total+=a[j]
            a[j]=total
        for j in range(n,m-1,-1):
            a[j]-=a[j-m]
    assert 2*sum(a)-a[n]==m**(2*r) and min(a)>0
    return a

class Schedule:
    def __init__(self,m,r,stride,names):
        self.m,self.r,self.stride=m,r,stride
        self.n=r*(m-1)
        self.total=m**(2*r)
        self.coeff=coefficients(m,r)
        self.rows=[]
        self.names=names
        for name in names:
            with open(directory/(name+'.csv'),encoding='utf-8',newline='') as f:
                self.rows.extend(DictReader(f))
        self.v=sorted(set(Q(row['v']) for row in self.rows))
        self.cos=[cosine_step(x*GAP*stride) for x in self.v]
        self.prev=self.cos[:]
        self.here=[U]*len(self.v)
        self.sums=[0]*len(self.v)
        self.wide=0
        self.steps=0

    def add(self,k,a,b):
        if k%self.stride:
            return
        j=k//self.stride
        if j>self.n:
            return
        assert j==self.steps
        self.steps+=1
        self.wide=max(self.wide,b-a)
        term=a*self.coeff[self.n-j]*(1 if j==0 else 2)
        for i,c in enumerate(self.cos):
            x=self.here[i]
            assert abs(x)<=2*U
            self.sums[i]+=term*x
            self.prev[i],self.here[i]=x,((2*c*x)>>P)-self.prev[i]

    def check(self):
        # cos((j+1)t)=2cos(t)cos(jt)-cos((j-1)t). Each step has
        # residual <= 5/U including one rounding and |x|<=2.
        # The exact recurrence propagates a unit impulse by at most
        # j+1 at delay j, from |sin((j+1)t)| <= (j+1)|sin t|.
        # The initial errors are 0 and <= 1/U. Hence 6(n+1)^2/U suffices.
        assert self.steps==self.n+1
        error=Q(self.wide+6*(self.n+1)**2,U)
        assert error<Q(1,10**33)
        vals={v:Q(s,U*U*self.total) for v,s in zip(self.v,self.sums)}
        for row in self.rows:
            t=re.fullmatch(r'\[([^ ]+) \+/- ([^ ]+)\]',row['B'])
            assert t
            mid,rad=map(Q,t.groups())
            value=vals[Q(row['v'])]
            assert abs(mid-value)+error<=rad,(row,error)
        print(*self.names,'distinct frequencies',len(self.v),'balls checked',len(self.rows),
              'absolute error below 10^-33',flush=True)

def main():
    groups=[Schedule(2048,3,128,['excluded','possible']),
            Schedule(2**18,3,1,['existence']),
            Schedule(2**17,6,1,['finer-exclusions'])]
    for k,(a,b) in enumerate(signal(max(g.n*g.stride for g in groups))):
        for g in groups:
            g.add(k,a,b)
        if k and k%150000==0:
            print('lag index',k,flush=True)
    for g in groups:
        g.check()
    print('all B(v) balls independently recomputed with integers and fractions')

if __name__=='__main__':
    main()

