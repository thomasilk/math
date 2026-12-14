"""Independent check of the encoder's bounds with python-flint 0.9.0.
Run with Python 3 and Node.js 20+ in this directory. No network needed.
The mathematical proofs are in ../MathLab. This checks the JS experiment.
"""
from pathlib import Path
import json,random,subprocess
from flint import arb,ctx
here=Path(__file__).parent
ctx.prec=2304

sets={
    (1,0):(5,[1147]),
    (2,0):(29,[1506]*2),
    (3,0):(111,[1750]*3),
    (4,0):(374,[1937]*4),
    (3,1):(110,[1600,1600,1750]),
    (4,1):(371,[1900,1900,1900,1937])
}

def certify_plans():
    for (m,t),(B,V) in sets.items():
        margins=[]
        for i,U in enumerate(V):
            L=arb(U)/1000
            assert L<2<L+m
            last=B-(B-i)%m
            assert last%m==i and last<=B<last+m
            for j,W in enumerate(V):
                T=arb(W)/1000
                margins.extend([L.exp()-T-i-2,T+m+2+last-(L+m).exp()])
        assert all(x>0 for x in margins)
        print('pass',m,'delay',t,'cap',B,'min slack',min(margins,key=float).str(12))

obstructions=[
 (1,4,[0]*30,1146,2091,1146,2091,False),
 (2,28,[0,1,0,0,1],1000,4000,1500,3485,False),
 (3,109,[0,1,1,1],1000,5000,1748,4738,False),
 (4,370,[0,1,0,1,2],1000,6000,1935,5930,False),
 (3,110,[0,1,1,1],1748,4743,1748,4743,True),
 (4,373,[1,0,3,0,1,3],1936,5935,1936,5935,True)
]
def certify_lower():
    for m,B,s,A,C,E,F,causal in obstructions:
        A,C,E,F=(arb(k)/1000 for k in (A,C,E,F))
        assert (E.exp()-E)<(m+1)
        assert F.exp()-F>B+3-m
        if causal:assert (A-E).contains(0) and (C-F).contains(0)
        else:
            assert A.exp()-A<2 and C.exp()-C>B+2
            assert (B+1-m)%m==m-1
        print('exclude',m,'cap',B,'causal only' if causal else 'any delay')
        states=[(arb(2),())]
        for i,v in enumerate(s,1):
            nexts=[]
            for x,path in states:
                z=x.exp()-2
                for d in range(v,B+1,m):
                    y=z-d
                    if i==len(s) and E-1<y<F+1:
                        print('  last',y.str(15),'via',*path,d)
                    a,c=(A,C) if i<len(s) else (E,F)
                    if y<a or y>c:continue
                    assert a<y<c
                    nexts.append((y,path+(d,)))
            if i!=len(s):
                assert nexts
                if len(s)<10:print('  alive',i,[y.str(11) for y,_ in nexts])
            states=nexts
        assert not states

def inside(x,q):
    l,h=q
    if l==h:
        assert x==arb(l)
    else:
        assert arb(l)<x<arb(h),(x.str(18),q)

def crosscheck():
    rng=random.Random(1729)
    js=r"""
    const m=require('./engine.js'),s=require('node:fs').readFileSync(0,'utf-8'),v=JSON.parse(s);
    for(const [k,p,a,t] of v){
      if(t!==null) require('node:assert/strict').deepEqual(m.utf(t),a);
      const r=m.run(a,k,!!p),digits=m.parse(r.digits.join(' '));
      if(m.recover(digits,k)!==a.join('') || (t!==null&&m.recover(digits,k,true)!==t))
        throw Error('decode');
      console.log(JSON.stringify(r));
    }"""
    jobs=[]
    for m,p in sets:
        for l in (1,2,4,8,16,32,56,96,160):
            for _ in range(4):
                jobs.append([m,p,rng.choices(range(m),k=l),None])
        jobs.append([m,p,[m-1]*160,None])
        jobs.append([m,p,[0]*160,None])
        if m==4:
            for t in ['π','Alpöge','OpenAI','Claude','Lean','Lyra','2','∑ √x','Σ₁', '𝔸  🐈','💻'*10,'\ufeffzero','å\nü']:
                a=[(b>>j)&3 for b in t.encode('utf8') for j in (6,4,2,0)]
                jobs.append([m,p,a,t])
    proc=subprocess.run(['node','-e',js],cwd=here,input=json.dumps(jobs),capture_output=True,text=True,check=True)
    out=proc.stdout.splitlines()
    assert len(out)==len(jobs)
    total=0
    for (m,p,a,t),raw in zip(jobs,out):
        B,V=sets[m,p]
        r=json.loads(raw)
        y=arb(2)
        den=1
        assert len(r['steps'])==len(r['error'])==len(r['digits'])==len(a)
        assert r['p']['B']==B and r['p']['v']==V
        for i,(row,err,d) in enumerate(zip(r['steps'],r['error'],r['digits'])):
            inside(y,row['x'])
            z=y.exp()
            inside(z,row['e'])
            b=a[i]
            c=(a+[0])[i+1]
            v=arb(V[c])/1000
            j=(z-2-v-b)/m
            expect=min((B-b)//m,int(j.floor().unique_fmpz()))
            assert d==b+m*expect==row['d'] and 0<=d<=B
            assert row['a']==b and row['c']==c and row['j']==expect
            y=z-d-2
            inside(y,row['next'])
            assert v<y<v+m
            den*=d+2
            n=err['n']
            assert den==int(err['q']) and den<6*10**(n+1)
            assert n==0 or 6*10**n<=den
            total+=1
        val=arb(0)
        for d in r['digits'][::-1]:val=(val+2+d).log()
        assert 0<2-val<arb(6)/den
        if t in ('Lyra','Lean','π','2','Alpöge'):
            print(repr(t),'peek',p,'digits',r['digits'],'cut error',(2-val).str(10))
    print('Arb cross-check passed',len(jobs),'messages',total,'steps at',ctx.prec,'bits')
if __name__=='__main__':
    assert __debug__
    certify_plans()
    certify_lower()
    crosscheck()

