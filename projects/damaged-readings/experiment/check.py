#!/usr/bin/env python3
"""Independent checks of the interpolation experiment. Requires Node and Python 3.9+."""
import itertools as it
import json, random, subprocess
from pathlib import Path
from functools import lru_cache
DIR=Path(__file__).resolve().parent
rng=random.Random(20261214)
def span(p,n,A,orth=False):
    # Eliminate from left to right. The nullspace option outputs a basis of
    # column solutions of Ax=0, in the order of the free coordinates.
    rows=[[a%p for a in row] for row in A]
    piv=[]
    for j in range(n):
        i=len(piv)
        b=next((b for b in range(i,len(rows)) if rows[b][j]),None)
        if b is None:continue
        rows[i],rows[b]=rows[b],rows[i]
        c=pow(rows[i][j],-1,p)
        rows[i]=[c*u%p for u in rows[i]]
        for l,w in enumerate(rows):
            if l!=i and w[j]:
                rows[l]=[(v-w[j]*u)%p for (u,v) in zip(rows[i],w)]
        piv.append(j)
    if not orth:return rows[:len(piv)]
    out=[]
    for j in set(range(n)).difference(piv):
        x=[0]*n
        x[j]=1
        for i,k in enumerate(piv):x[k]=-rows[i][j]%p
        out.append(x)
    return out
def coeff(p,r,S,d):
    # Unknowns for ALL polynomial coefficients plus separate variables
    # for linear combinations of the supplied generators at each site.
    z=[(i,j) for i,b in enumerate(r) for j in range(d+b+1)]
    q=len(z)
    t=q+sum(len(A) for _,A in S)
    n=len(r)
    def rows(y,derivative=False):
        return [[(0 if u!=i else j*pow(y,j-1,p)%p if derivative and j else 0 if derivative
                   else pow(y,j,p)) for u,j in z]+[0]*(t-len(z)) for i in range(n)]
    equations=[]
    for a,A in S:
        M=rows(a)
        for v in A:
            for i,b in enumerate(v):M[i][q]=-b%p
            q+=1
        equations.extend(M)
    sols=span(p,t,equations,True)
    def spaces(y):
        R=rows(y)
        def evaluate(B,C):
            return [[sum(i*j for i,j in zip(u,v))%p for u in B] for v in C]
        E=evaluate(R,sols)
        G=evaluate(rows(y,True),span(p,t,equations+R,True))
        return [len(sols),span(p,n,E),span(p,n,E+G)]
    return spaces
def intersect(p,n,A,B):
    cols=[[u[i] for u in A+B] for i in range(n)]
    rel=span(p,len(A)+len(B),cols,True)
    return span(p,n,[[sum(c*x[i] for c,x in zip(v,A))%p for i in range(n)] for v in rel])

# Change of viewpoint. Enumerate every possible scalar rational function of
# admissible height and its values on the entire field. A primitive column
# cannot vanish in both entries. Nonprimitive ones never lower the price.
@lru_cache(None)
def all_maps(p,r):
    m=max(map(abs,r))
    d=p+m
    terms=[list(it.product(range(p),repeat=d+u+1)) for u in r]
    def record(t,j):
        h=max([i for i,a in enumerate(t) if a]+[-100])-j
        return h, [sum(a*pow(x,i,p) for i,a in enumerate(t))%p for x in range(p)]
    A=[record(t,r[0]) for t in terms[0]]
    B=[record(t,r[1]) for t in terms[1]]
    best={}
    for (j0,col),(j1,row) in it.product(A,B):
        if any(a==b==0 for a,b in zip(col,row)):continue
        key=tuple((1,b*pow(a,-1,p)%p) if a else (0,1) for a,b in zip(col,row))
        best[key]=min(best.get(key,d),max(j0,j1))
    assert len(best)==(p+1)**p
    return list(best.items())
def rank_one(p,r,S):
    ans={}
    for line,h in all_maps(p,r):
        c=h+sum(not W or len(W)==1 and tuple(W[0])!=line[a] for a,W in S)
        for a,v in enumerate(line):
            ans[a,v]=min(ans.get((a,v),999),c)
    return ans
def small(p,r):
    lines=[[[1,i]] for i in range(p)]+[[[0,1]]]
    spaces=[[]]+lines+[[[1,0],[0,1]]]
    for reports in it.product([None]+spaces,repeat=p):
        S=[[a,W] for a,W in enumerate(reports) if W is not None]
        yield [p,r,S,[[y,spaces] for y in range(p)],True]

def small3():
    v=[list(q) for q in it.product([0,1],repeat=3) if any(q)]
    # In binary three-space each plane is the annihilator of exactly one line.
    spaces=[[]]+[[u] for u in v]+[span(2,3,span(2,3,[u],True)) for u in v]+[[[1,0,0],[0,1,0],[0,0,1]]]
    assert len(set(map(str,spaces)))==16
    for W0,W1 in it.product([None]+spaces,repeat=2):
        S=[[a,W] for a,W in enumerate([W0,W1]) if W is not None]
        yield [2,(0,0,0),S,[[0,spaces],[1,spaces]],'small3']

@lru_cache(None)
def models3():
    # Direct primitive vectors for k=1 and normal vectors for k=2. The
    # two field values are either equal (constant vector) or independent
    # (their affine interpolation has height one and no common zero).
    # No higher degree can improve the price for those same two values.
    tags={}
    for poly in it.product(it.product(range(2),repeat=3),repeat=3):
        deg=max([i for t in poly for i,c in enumerate(t) if c]+[-1])
        pair=tuple(tuple(sum(t[j]*x**j for j in range(3))%2 for t in poly) for x in (0,1))
        if not all(any(x) for x in pair):continue
        for k in (1,2):
            vals=[ [list(v)] if k==1 else span(2,3,span(2,3,[v],True)) for v in pair]
            key=tuple(tuple(tuple(row) for row in A) for A in vals)
            tags[key]=min(tags.get(key,2),deg)
    return [([list(map(list,U)) for U in pair],h) for pair,h in tags.items()]

def price3(S):
    prices={}
    for pair,h in models3():
        c=h+sum(len(pair[a])-len(intersect(2,3,pair[a],U)) for a,U in S)
        for a,A in enumerate(pair):
            tag=(a,len(A),str(A))
            prices[tag]=min(prices.get(tag,999),c)
    return prices

def larger(count):
    for _ in range(count):
        p=rng.choice([2,3,5,7,11,13])
        n=rng.randrange(1,8)
        r=[rng.randrange(-2,3) for _ in range(n)]
        mat=lambda k:[[rng.randrange(p) for _ in range(n)] for _ in range(k)]
        S=[[a,mat(rng.randrange(n+2))] for a in rng.sample(range(p),rng.randint(0,min(7,p)))]
        yield [p,r,S,[[y,[mat(rng.randrange(1,n+2)) for _ in range(3)]] for y in rng.sample(range(p),min(2,p))],False]


NODE=r"""
const {solver}=require('./engine');
const cases=JSON.parse(require('fs').readFileSync(0,'utf8'));
for(const [p,r,S,requests] of cases){
  const s=solver(p,r,S), answers=[];
  for(let k=0;k<=r.length;k++)s.best(k);
  for(const [y,planes] of requests){
    let spaces;
    const opt=planes.map(P=>{
      const t=s.forced(y,P);
      if(!spaces)spaces=t.rows.map(q=>[q.E,q.F,q.L]);
      return [t.bill,t.naive,t.best,t.unique,t.rows.map(q=>q.H),t.choices];
    });
    answers.push({spaces,opt});
  }
  console.log(JSON.stringify([s.sorted,answers]));
}
"""
def run():
    tests=[]
    for r in it.product([-1,0,1],repeat=2):tests.extend(small(2,r))
    tests.extend(small(3,(0,0)))
    tests.extend(small3())
    print('Exhaustive report arrays and shifts:',len(tests),flush=True)
    tests.extend(larger(240))
    bill_count=gaussian=enum=wrong=counts=three=0
    for j in range(0,len(tests),30):
        block=tests[j:j+30]
        result=subprocess.run(['node','-e',NODE],input=json.dumps(block),text=True,cwd=DIR,stdout=subprocess.PIPE,check=True)
        lines=result.stdout.splitlines()
        assert len(block)==len(lines)
        for (p,r,S,requests,check),s in zip(block,lines):
            weights,answers=json.loads(s)
            n=len(r)
            N=len(S)
            m=max(map(abs,r))
            if check=='small3':prices=price3(S)
            elif check:prices=rank_one(p,tuple(r),S)
            T=[[a,span(p,n,W)] for a,W in S]
            grades=range(-m,N+m+1)
            direct=[coeff(p,r,T,d) for d in grades]
            assert sum(weights)==sum(n-len(W) for a,W in T)-sum(r)
            assert len(requests)==len(answers)
            for (y,planes),answer in zip(requests,answers):
                deleted=[x for x in T if x[0]!=y]
                prev=0
                rec=[]
                for d,calculate,(E,F,L) in zip(grades,direct,answer['spaces']):
                    count,raw,fiber=calculate(y)
                    low=coeff(p,r,deleted,d-1)(y)[1]
                    assert (E,F,L)==(raw,fiber,low),(p,r,S,y,d,E,F,L,raw,fiber,low)
                    assert len(F)==count-prev==sum(x<=d for x in weights)
                    prev=count
                    rec.append((raw,low))
                    gaussian+=1
                assert len(rec)==len(grades)
                for target,(bill,naive,best,unique,H,choices) in zip(planes,answer['opt']):
                    P=span(p,n,target)
                    k=len(P)
                    assert len(H)==len(grades)
                    for h,(E,L) in zip(H,rec):
                        assert h==span(p,n,intersect(p,n,P,E)+intersect(p,n,P,L))
                    assert bill==sum(k-len(v) for v in H)-m*k
                    assert best==sum(weights[:k])<=naive<=bill
                    assert unique==(k==0 or k==n or weights[k-1]<weights[k])
                    if check=='small3' and k in [1,2]:
                        assert prices[y,k,str(P)]==bill,(S,y,k,P,prices[y,k,str(P)],bill)
                        shown=[v for (z,t,u),v in prices.items() if z==y and t==k]
                        assert len(shown)==7
                        assert min(shown)==best
                        assert int(choices)==shown.count(best)
                        assert unique==(int(choices)==1)
                        three+=1
                    elif check and k==1:
                        assert prices[y,tuple(P[0])]==bill
                        assert min(prices.values())==best
                        assert int(choices)==sum(v==best for (z,u),v in prices.items() if z==y)
                        assert unique==(int(choices)==1)
                        enum+=1
                    if check and k in (0,n):assert int(choices)==1
                    if check:counts+=1
                    if naive<bill:wrong+=1
                    bill_count+=1
    print('Report arrays including seeded larger tests:',len(tests))
    print('Direct block matrix and derivative checks:',gaussian)
    print('Prescribed prices with attained polynomial certificates:',bill_count)
    print('Exhaustive line prices checked by independent enumeration:',enum)
    print('Exhaustive binary rank-one and rank-two prices in three dimensions:',three)
    print('Winning value counts compared with enumeration including trivial ranks:',counts)
    print('Strict underestimates from intersecting after taking the span:',wrong)
    assert wrong>0
if __name__=='__main__':run()

