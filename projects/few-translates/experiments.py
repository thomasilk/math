#!/usr/bin/env python3
"""Check the examples with the Python standard library (3.11+).
Small linear algebra is exact. The large star examples use decimal
approximations at two precisions and are illustrations, not proof input.
"""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path
import csv

HERE = Path(__file__).parent

def tr(A):
    return sum(A[i][i] for i in range(len(A)))

def dot(u, v):
    return sum(x*y for x,y in zip(u,v,strict=True))

def matvec(A, v):
    return tuple(dot(r,v) for r in A)

def mul(A, B):
    return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)

def ortho(rows):
    out=[]
    for row in rows:
        v=tuple(map(F,row))
        for w in out:
            c=dot(v,w)/dot(w,w)
            v=tuple(x-c*y for x,y in zip(v,w))
        if any(v):
            out.append(v)
    return tuple(out)

def table(d, f):
    return tuple(tuple(f(i,j) for j in range(d)) for i in range(d))

def projector(d, rows):
    cols=ortho(rows)
    return table(d,lambda i,j: sum((v[i]*v[j]/dot(v,v) for v in cols), F(0)))

def units(d):
    return table(d,lambda i,j: F(int(i==j)))

def simulate(name, d, blocks, horizon, equal=False):
    """Finite projectors, sampled uniformly. Enumerate sets by exact DP."""
    m=len(blocks)
    X=[projector(d,rows) for rows in blocks]
    assert all(mul(T,T)==T for T in X)
    if name=='four rays':
        assert mul(X[0], X[-1]) != mul(X[-1], X[0])
    A=table(d,lambda i,j: sum(T[i][j] for T in X)/m)
    B=table(d,lambda i,j:F(int(i==j))-A[i][j])
    a,b=tr(A),tr(mul(A,A))
    powers=[units(d)]
    for _ in range(horizon):
        powers.append(mul(powers[-1],B))

    @lru_cache(None)
    def basis(mask):
        return ortho(v for i,block in enumerate(blocks) if (mask>>i)&1 for v in block)
    @lru_cache(None)
    def cost(mask,t):
        """Trace of B^t on the part still missing."""
        M=powers[t]
        return tr(M)-sum(dot(v,matvec(M,v))/dot(v,v) for v in basis(mask))

    def select(t):
        mask=0
        out=[]
        for r in range(t,0,-1):
            scores=[(cost(mask|(1<<i),r-1),i) for i in range(m)]
            assert sum(v for v,_ in scores)/m <= cost(mask,r)
            _,i=min(scores)
            mask |= 1<<i
            out.append(i+1)
        return out, len(basis(mask))
    dist={0:F(1)}
    rows=[]
    for t,M in enumerate(powers):
        assert sum(dist.values())==1
        exact=sum(p*len(basis(mask)) for mask,p in dist.items())
        spectrum=d-tr(M)
        two=a*a/b*(1-(1-b/a)**t)
        path,best=select(t)
        assert two<=spectrum<=exact
        assert spectrum<=best
        if equal:
            assert two==spectrum==exact
        if name=='four rays' and t==3:
            assert exact==F(37,16) and spectrum==F(65,32) and two==F(129,64)
        rows.append((name,t,two,spectrum,exact,best,' '.join(map(str,path))))
        if t==horizon:
            break
        new={}
        for mask,p in dist.items():
            for i in range(m):
                n=mask|(1<<i)
                new[n]=new.get(n,F(0))+p/m
        dist=new
    return rows

def stars(N,prec):
    """Each step shrinks the uncovered fraction by (m-i-k)/(m-i)."""
    with localcontext() as ctx:
        ctx.prec=prec
        x=D(N)
        m,k=N**4,N**3
        r=(8*x-1)**2/(8*x*(8*x+1))
        L=(1+2*x).ln()
        t=int(x*L/r)
        assert t*r/x<=L<(t+1)*r/x
        z=D(1)
        for i in range(t):
            z*=D(m-i-k)/D(m-i)
        if N<=10:
            direct=D(comb(m-t,k))/D(comb(m,k))
            assert abs(z-direct)<D(10)**(-prec+3)
        lost=x*(1-r+r*z)
        low=x*(1-r+r*(-8*L/x).exp()/(1+2*x))
        assert low<=lost<D(7)/8
        return (N,t,*(format(v,'.9f') for v in (x*(1-r),x*r*z,lost,low)))

def enumerate_stars():
    for m in range(2,10):
        for k in range(1,m):
            labels=range(m)
            cells=list(map(frozenset,combinations(labels,k)))
            stars=[{j for j,c in enumerate(cells) if i in c} for i in labels]
            assert m*len(stars[0])==k*len(cells)
            for t in range(m+1):
                for L in combinations(labels,t):
                    uncovered=len(cells)-len(set().union(*(stars[i] for i in L)))
                    assert uncovered==comb(m-t,k)
    print("All stars and all choices verified for 2 to 9 labels.")

def save(filename, headers, rows):
    with open(HERE/filename,'w',encoding='utf-8',newline='') as f:
        csv.writer(f).writerows([headers]+rows)

if __name__=='__main__':
    e=units(3)
    rays=[(v,) for v in (*e,(1,1,1))]
    pairs=list(combinations(units(6)[:4],2))
    planes=[(e[0],e[1]),(e[0],(1,1,1)),(e[2],(2,1,-1)),((0,1,1),(3,2,1))]
    results=simulate('four rays',3,rays,10)
    results+=simulate('six pairs',6,pairs,10,True)
    results+=simulate('four planes',3,planes,10)
    save('coverage.csv',['example','t','two moments','spectrum','mean rank','selected rank','selected draws'],results)
    print(len(results),"rational coverage rows verified, including noncommuting projectors.")
    enumerate_stars()
    data=[]
    for n in [4,9,16,25,100,400,1600,10000]:
        row=stars(n,48)
        assert row==stars(n,75)
        print(*row)
        data.append(row)
    save('stars.csv',['N','max t','scaled inactive','scaled live missed','scaled total missed','scaled lower bound'],data)

