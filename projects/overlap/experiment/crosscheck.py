"""Independent rational coordinates for a deterministic family of recipes.

Run with Python 3.11+ in the directory containing test.js. Needs Node 20+.
No third-party packages. The chosen coordinate system is explained in README.
"""
import json
from fractions import Fraction as F
import random
from subprocess import check_output
from pathlib import Path

seed = 471908
g = random.Random(seed)
here = Path(__file__).resolve().parent
items = [
    "1", "t", "u", "x", "y", "r", "s", "(r*s)", "h", "h^2",
    "(1/(1+x))", "(1/(2+x))", "(1/(t+u))", "v", "x^2",
    "(t*u)", "y^-1", "((x-1)/(y+1))"
]
def vec(*entries):
    v = [F(0)]*len(items)
    for j, q in entries:
        v[j] += q
    return tuple(v)
zero = vec()
def combine(a,b,k):
    return tuple(x+y*k for x,y in zip(a,b))
def evaluate(coeffs, coords):
    v=zero
    for key,q in coeffs:
        v=combine(v,coords[key],F(q))
    return v

# Python eliminates by columns, starting on the right, with full elimination
# above and below each pivot. It never reads the calculator's chosen axes.
def rank(rows):
    work=list(rows)
    piv=0
    for j in reversed(range(len(items))):
        k=next((k for k in range(piv,len(work)) if work[k][j]),None)
        if k is None:
            continue
        work[piv],work[k]=work[k],work[piv]
        for i in range(len(work)):
            if i!=piv and work[i][j]:
                work[i]=combine(work[i],work[piv],-work[i][j]/work[piv][j])
        piv+=1
    return piv

def program(n,side,mode):
    if mode==0:
        defs=["t=log(2)","u=log(3)","x=exp(1)","y=exp(x)",
              "r=exp(t/2)","s=exp(u/2)","h=exp(t/3)","v=exp(1/2)"]
        directions=[vec((1,1)),vec((2,1)),vec((0,1)),vec((3,1)),
                    vec((1,F(1,2))),vec((2,F(1,2))),vec((1,F(1,3))),vec((0,F(1,2)))]
        choices=range(len(items))
    elif mode==1:
        defs=["t=log(2)","u=log(3)","r=exp(t/2)","s=exp(u/2)"]
        directions=[vec((1,1)),vec((2,1)),vec((1,F(1,2))),vec((2,F(1,2)))]
        choices=[0,1,2,5,6,7,12,15]
    elif mode==2:
        defs=["x=exp(1)","y=exp(x)","v=exp(1/2)"]
        directions=[vec((0,1)),vec((3,1)),vec((0,F(1,2)))]
        choices=[0,3,4,10,11,13,14,16,17]
    else:
        defs=[];directions=[];choices=[]
    for i in range(n):
        if not choices or g.randrange(4)==0:
            a,b=g.randrange(-3,4),g.randrange(-3,4)
            U=2**max(a,0)*3**max(b,0); V=2**max(-a,0)*3**max(-b,0)
            defs.append(f"o{i}=log({U}/{V})")
            directions.append(vec((1,a),(2,b)))
        else:
            selected=g.sample(choices,g.randint(1,4))
            terms=[]; d=zero
            for j in selected:
                q=F(g.randrange(-4,5),g.randrange(1,4))
                terms.append(f"({q})*{items[j]}")
                d=combine(d,vec((j,1)),q)
            defs.append(f"o{i}=exp("+"+".join(terms)+")")
            directions.append(d)
    labels={side+str(i+1):d for i,d in enumerate(directions)}
    # Duplicate the first computed value by algebra, without an additional call.
    defs.append("last=o0+(o0-1)/(o0^2+1)")
    return "\n".join(defs),labels

def main():
    jobs=[]
    for k in range(196):
        a,va=program(g.randrange(1,8),"A",k//4%4)
        b,vb=program(g.randrange(1,8),"B",k%4)
        jobs.append(((a,b),va|vb))
    batch=json.dumps([p for p,_ in jobs])
    out=check_output(["node","test.js","--batch"],cwd=here,input=batch,text=True)
    msg,res=out.split("\n",1)
    print(msg)
    outputs=json.loads(res)
    assert len(outputs)==len(jobs)
    nrows,nw,nc=0,0,0
    for case, ((inp,co),r) in enumerate(zip(jobs,outputs)):
        for side in "AB":
            ids=[x for x in co if x[0]==side]
            assert ids==[rec["id"] for rec in r[side]["calls"]]
            selected=[]
            for rec in r[side]["calls"]:
                x=rec["id"]
                if rec["depends"] is None:
                    selected.append(x)
                else:
                    assert all(k in selected for k,q in rec["depends"])
                    assert evaluate(rec["depends"],co)==co[x],(case,x)
                    nw+=1
                nrows+=1
            assert rank([co[k] for k in selected])==len(selected)==r[side]["rank"]
        assert rank(co.values())==r["rank"],case
        common=[]
        for witness in r["shared"]:
            assert all(k.startswith(s) for s in ("A","B") for k,q in witness[s])
            value=evaluate(witness["A"],co)
            assert value==evaluate(witness["B"],co)
            common.append(value)
        assert rank(common)==len(common)==r["A"]["rank"]+r["B"]["rank"]-r["rank"]
        nc+=len(common)
    print("Seed",seed)
    print(len(jobs),"paired calculations,",nrows,"calls,",nw,"redundancy witnesses and",
          nc,"shared directions checked using separate rational arithmetic.")
if __name__=="__main__":
    assert __debug__
    main()

