"""Independent check of the logical deductions from the B(v) balls.

Uses only the Python standard library, integers and rational numbers.
It trusts the B(v) enclosures in the CSV files. Run locate.py to compute
them. The count columns and reported tail bounds are never read.
"""
from csv import DictReader
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re
if not __debug__:
    raise RuntimeError("Run without -O so that all checks are enabled.")

root=Path(__file__).parent

def rows(name):
    with open(root/(name+'.csv'),encoding='utf-8',newline='') as f:
        return list(DictReader(f))

def bounds(val):
    m=re.fullmatch(r'\[([^ ]+) \+/- ([^ ]+)\]',val)
    assert m,val
    mid,rad=map(Q,m.groups())
    assert rad>=0 and mid>rad
    return mid-rad,mid+rad

def sinc_lower(x):
    # The first unused term is positive and the tail decreases in magnitude.
    assert 0<=x<Q(314,100)
    s=sum((-x*x)**k/factorial(2*k+1) for k in range(12))
    assert 0<s<=1
    return s

def check_upper(row,L,r,threshold):
    a=Q(row['left']);b=Q(row['right']);v=Q(row['v'])
    assert 0<=a<b<=35
    x=L*max(abs(v-a),abs(v-b))/2
    c=sinc_lower(x)
    _,upper=bounds(row['B'])
    assert upper*(Q(1,4)+b*b)<threshold*c**(2*r)
    return (a,b)

def covers(a,b,sets):
    pos=a
    for l,u in sorted(sets):
        assert l<=pos and a<=l<u<=b,(a,b,l,u,pos)
        pos=max(pos,u)
    assert pos==b

def lower_log(x):
    y=(x-1)/(x+1)
    assert 0<y<1
    return 2*sum(y**(2*j+1)/(2*j+1) for j in range(10))

# Upper bound for the mass from gamma_E <= H_512 - log(512) and pi > 3.14.
gamma=sum(Q(1,j) for j in range(1,513))-9*lower_log(Q(2))
s0=2+gamma-2*lower_log(Q(2))-lower_log(Q(314,100))
assert s0<Q(1,20)

# With Y=2^17 and h=2/Y, J(0)-J(h) <= h H_N / 2 + 1/(4N).
# This uses 1-exp(-u) <= min(1,u), then an integral bound on sum j^-2.
N=2**15
assert sum((10**6+j-1)//j for j in range(1,N+1))<12*10**6
Y=2**17
h=Q(2,Y)
m=2**18
tail=2*(h+6*h+Q(1,4*N))
assert 3*sinc_lower(Q(3,m))>Q(299,100)
off=Q(1,20)/Q(299,100)**6
assert tail+off<Q(3,10**4)
witness={}
for row in rows('existence'):
    v=Q(row['v']);l=Q(row['left']);u=Q(row['right'])
    assert l==v-Q(6,5) and u==v+Q(6,5) and 0<l<u<35
    assert (Y+abs(v))*5<m*Q(314,100)
    assert bounds(row['B'])[0]>Q(3,10**4)
    witness[v]=(l,u)
assert sorted(witness)==[14,21,25,30,33]
ordered=sorted(witness.values())
assert all(a[1]<b[0] for a,b in zip(ordered,ordered[1:]))

outside=[check_upper(row,Q(5),3,1) for row in rows('excluded')]
inside={Q(row['center']):check_upper(row,Q(5),3,2) for row in rows('possible')}
assert set(witness)==set(inside)
covers(Q(0),Q(35),outside+list(inside.values()))
for v,(a,b) in inside.items():
    l,u=witness[v]
    assert l<a<b<u

extra={v:[] for v in witness}
for row in rows('finer-exclusions'):
    extra[Q(row['center'])].append(check_upper(row,Q(5,2),6,1))
endpoints=[('14.134725133','14.134725153'),('21.022039618','21.022039668'),
           ('25.010857544','25.010857613'),('30.424876085','30.424876169'),
           ('32.935061540','32.935061634')]
final=rows('intervals')
assert len(final)==len(witness)
for v,row,(a,b) in zip(sorted(witness),final,endpoints):
    assert Q(row['center'])==v
    l,u=Q(row['rational lower']),Q(row['rational upper'])
    assert Q(a)<=l<u<=Q(b) and Q(b)-Q(a)<Q(1,10**7)
    covers(*inside[v],extra[v]+[(l,u)])
    print('one simple ordinate in',l,u)
print('coarse exclusions',len(outside),'fine exclusions',sum(map(len,extra.values())))
print('all rational deductions and interval covers passed')

