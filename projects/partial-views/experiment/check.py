"""Check the demo using Python 3.10+ and Node.js 18+. No pip or npm packages.

Run with assertions enabled. Python supplies an independent enumeration and
grid optimizer. Node runs the actual script embedded in the offline page.
"""
import json, math, random, subprocess
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Please run without Python's -O flag")
HERE=Path(__file__).resolve().parent
assert (HERE/'engine.js').read_text() in (HERE/'Measure.html').read_text()
def node(script, data=None):
    p=subprocess.run(['node','-e',"""
const d=require('./engine.js');
const inp=JSON.parse(require('fs').readFileSync(0,'utf8'));
const out=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v));
"""+script], cwd=HERE,input=json.dumps(data),text=True,check=True,stdout=subprocess.PIPE)
    return [json.loads(line) for line in p.stdout.splitlines()]

rng=random.Random(20261214)
A=range(8)
abc=list(product(range(2),repeat=3))
def err(x,y):
    a,b,c=abc[x];i,j,k=abc[y]
    return abc.index(((a+i)%2,(b+j)%2,(c+k+a*i*j)%2))
def sets(mask,n=8):
    return [i for i in range(n) if mask>>i&1]
def bits(members):
    return sum(1<<i for i in set(members))
def rep(key,x):
    a,b,c=abc[x]
    return {'prefix':(a,(a,b),(a,b,c)), 'pairs':((a,b),(b,c),(a,c)),
            'parity':(a,b,(a+c)%2), 'mixed':((a+b)%2,(b+c)%2,(a,b,c))}[key]

def test_prices():
    assert err(err(4,4),2)==2 and err(4,err(4,2))==3
    cuts={'prefix':[(20,8,4),(30,4,2),(60,2,1)],'pairs':[(30,8,1)],
          'parity':[(60,8,1)],'mixed':[(30,8,2),(60,2,1)]}
    tested=0
    for key,levels in cuts.items():
        op=err if key=='prefix' else lambda x,y:x^y
        # Each table is Latin. Reconstruct the operations induced on reports.
        for xs in [list(A)]+[[rep(key,x)[i] for x in A] for i in range(3)]:
            prod={}
            for a,b in product(A,repeat=2):
                k=xs[a],xs[b]
                assert prod.setdefault(k,xs[op(a,b)])==xs[op(a,b)]
            for t in set(xs):
                assert {prod[t,y] for y in xs}=={prod[y,t] for y in xs}==set(xs)
        data=[]
        for s in range(1,256):
            u=sets(s)
            values=[len(set(row)) for row in zip(*(rep(key,x) for x in u))]
            data.append((s,len(u),values,len({op(x,y) for x in u for y in u})==len(u)))
        grid=[(t,)*3 for t in range(73)]
        grid+=list(product([0,20,30,60,72],repeat=3))
        grid+=[tuple(rng.randint(0,72) for _ in range(3)) for _ in range(314)]
        results=node("""
const [k,grid]=inp,m=d.kinds[k];
out(d.sweep(k).filter(a=>a.m!==a.n).map(a=>[a.t,a.n,a.m]));
out(m.all.map(a=>[a.mask,a.n,a.count,a.square]));
out(Array.from({length:64},(_,j)=>m.op(j>>3,j&7)));
for(const prices of grid){
 let r=d.optimize(k,prices);
 out([r,Array.from({length:8},(_,x)=>d.blocks(r,x))]);
}
""",[key,grid])
        assert list(map(tuple,results[0]))==levels
        assert list(map(tuple,results[1]))==data
        assert results[2]==[op(x,y) for x,y in product(A,repeat=2)]
        assert len(results)==3+len(grid)
        last=None
        for i,(prices,(r,bs)) in enumerate(zip(grid,results[3:])):
            best=[];num,den=0,1
            for s,n,v,sq in data:
                u=n**60; w=math.prod(t**e for t,e in zip(v,prices))
                if u*den>num*w:
                    best=[]; num,den=u,w
                if u*den==num*w: best.append(s)
            assert best==r['masks']
            assert abs(r['score']-(math.log2(num)-math.log2(den))/60)<1e-12
            assert sum(int(data[s-1][3]) for s in best)==r['squares']>0
            for x in A:
                a=[s for s in best if s>>x&1]
                inner=bits(set.intersection(*(set(sets(s)) for s in a)))
                outer=bits(set.union(*(set(sets(s)) for s in a)))
                assert bs[x]==dict(inner=inner,outer=outer,at=len(a))
                assert inner in best and outer in best
                for j,t in (('inner',inner),('outer',outer)):
                    assert data[t-1][3] and all(bs[y][j]==t for y in sets(t))
                    assert t.bit_count()==bs[0][j].bit_count()
                if i and i<73:
                    assert outer & ~last[x]['inner']==0
            last=bs; tested+=1
    print('Price triples checked across four systems',tested,'with',tested*255,'set comparisons')
    
def test_budget():
    # value at (i,j,k) is largest sum permitted by pair sums i,j,k, all in 1/24 bit.
    # First put each possible triple at its exact resource consumption.
    size=49
    val=[-1]*(size**3)
    def at(a,b,c):
        return (a*size+b)*size+c
    for a,b,c in product(range(25),repeat=3):
        k=at(a+b,b+c,a+c)
        val[k]=max(val[k],a+b+c)
    # A resource limit admits every point below it in the product order.
    for a,b,c in product(range(size),repeat=3):
        k=at(a,b,c)
        for used,stride in zip((a,b,c),(size*size,size,1)):
            if used:
                val[k]=max(val[k],val[k-stride])
    cases=0
    for a in range(25):
        batch=node("""
for(let b=0;b<=24;b++)for(let c=0;c<=24;c++)for(let n=1;n<=12;n++){
 let q=d.schedule([inp,b,c],n);
 out([q.z,q.values,q.K,q.loss,q.wordCount,q.widths,q.costs])
}""",a)
        assert len(batch)==25*25*12
        for (b,c,n),(z,h,K,loss,w,width,costs) in zip(
                        product(range(25),range(25),range(1,13)),batch):
            B=(2*a,2*b,2*c)
            assert z==sum(h)==val[at(*B)]
            assert all(0<=v<=24 for v in h)
            assert all(z-v<=B[i] for v,i in zip(h,(1,2,0)))
            assert width==[v*n//24 for v in h] and sum(width)==K
            assert int(w)==2**K and n*z-24*K==loss and 0<=loss<72
            assert costs==[K-width[i] for i in (2,0,1)]
            assert all(24*p<=n*q for p,q in zip(costs,B))
            cases+=1
    print('Budget and length combinations checked against an independent grid search',cases)
    group=[([12]*3,5),([12]*3,6),([0,0,0],1),([24,24,24],12),([7,18,13],8)]
    group.extend(([rng.randint(0,24) for _ in range(3)],rng.randint(1,12)) for _ in range(200))
    words=node("""
for(let [b,n] of inp){
 let s=d.schedule(b,n),a=s.wordCount;
 let indices=a<=1024n ? Array.from({length:Number(a)},(_,j)=>BigInt(j)):[0n,a/3n,a/2n,a-1n];
 let caught=0;
 for(let j of [-1n,a]){try{d.word(s,j)}catch(e){caught++}}
 out([s,caught,indices.map(j=>[j,d.word(s,j)])]);
}""",group)
    assert len(words)==len(group)
    assert [int(s[0]['wordCount']) for s in words[:2]]==[64,512]
    checked=0
    for (bud,n),(s,caught,examples) in zip(group,words):
        assert s['n']==n and s['b']==[v*2 for v in bud] and caught==2
        obs=[set() for _ in range(3)]; codes=set()
        for j,msg in examples:
            v=msg['parts']
            assert len(v)==n and all(len(x)==3 and not (set(x)-{'0','1'}) for x in v)
            codes.add(tuple(v))
            payload=''
            for pos,x in enumerate(v):
                for i,bit in enumerate(x):
                    if pos<s['widths'][i]: payload+=bit
                    else: assert bit=='0'
            assert len(payload)==s['K'] and int('0'+payload,2)==int(j)
            for i,(l,r) in enumerate(((0,1),(1,2),(0,2))):
                expected=[y[l]+y[r] for y in v]
                assert expected==msg['reports'][i]
                obs[i].add(tuple(expected))
            checked+=1
        if s['K']<=10:
            assert len(codes)==2**s['K']
            assert list(map(len,obs))==[2**z for z in s['costs']]
    print('Encoded messages decoded and reports checked',checked)


def test_six():
    data=node("""
out(d.edges)
for(let m=1;m<64;m++)out(d.six(m));
for(let n=1;n<=12;n++){
 let v=[];
 for(let j=-1;j<n;j++)for(let r=0;r<(1<<n);r++){
   let p=d.pairWord(n,j,r);v.push([p.rows.join(''),p.columns.join('')])
 }
 out([d.witness(n),v])
}""")
    assert len(data)==76
    E=[(i,j) for i,j in product(range(3),repeat=2) if i!=j]
    assert list(map(tuple,data[0]))==E
    eq=0
    for mask,case in enumerate(data[1:64],1):
        S=[E[i] for i in sets(mask,6)]
        r,c=[len(set(v)) for v in zip(*S)]
        n=len(S)
        assert case==dict(n=n,r=r,c=c,lhs=n**4,rhs=2*(r*c)**3)
        assert n**4<=2*(r*c)**3
        if n**4==2*(r*c)**3:
            eq+=1; assert n==2 and r*c==2
    assert eq==6
    failures=[];count=0
    for n,(case,v) in enumerate(data[64:],1):
        rows,cols=map(set,zip(*v))
        M=len(set(map(tuple,v)))
        assert all(len(x)==len(y)==n and all((int(i),int(j)) in E for i,j in zip(x,y)) for x,y in v)
        assert M==len(v)==int(case['size'])
        assert len(rows)==int(case['a']) and len(cols)==int(case['b'])
        assert M**4==int(case['lhs'])
        assert 2**n*(len(rows)*len(cols))**3==int(case['rhs'])
        assert (int(case['lhs'])>int(case['rhs']))==(case['left']>case['right'])
        if int(case['lhs'])>int(case['rhs']): failures.append(n)
        if n==6: assert (M,len(rows),len(cols))==(448,13,64)
        count+=M
    assert failures==list(range(6,13))
    print('Six cells. Checked 63 sets, 6 equalities,',count,'words. First failure in this construction at n =',min(failures))


def test_exact():
    """Cross-check the formula against two slower methods and the highlighted examples."""
    from functools import lru_cache
    count=0
    for m,n,p in ((1,1,1),(2,2,2),(3,2,2),(2,3,2),(1,4,4),(2,2,4)):
        cells=list(product(range(m),range(n),range(p)))
        table={}
        for s in range(1<<len(cells)):
            code=[e for j,e in enumerate(cells) if s>>j&1]
            key=tuple(len({(e[i],e[j]) for e in code}) for i,j in ((0,1),(0,2),(1,2)))
            table[key]=max(table.get(key,0),len(code))
        for u,v,w in product(range(m*n+1),range(m*p+1),range(n*p+1)):
            t=table.get((u,v,w),0)
            for case in ((u-1,v,w),(u,v-1,w),(u,v,w-1)):
                t=max(t,table.get(case,0))
            table[u,v,w]=t
        cases=sorted(table)
        actual=node("for(let x of inp[1])out(d.plan(...inp[0],...x).count)",[[m,n,p],cases])
        assert actual==[table[x] for x in cases]
        count+=len(cases)
    print('Compared to every subset of six boxes across',count,'budget triples')

    @lru_cache(None)
    def slower(m,n,p,u,v,w):
        # Enumerate all decreasing pairs of lists via the first two entries.
        if not m or not u or not v or not w: return 0
        return max([0]+[min(w,i*j)+slower(m-1,min(i,u-i),min(j,v-j),u-i,v-j,w)
                    for i in range(1,min(u,n)+1) for j in range(1,min(v,p)+1)])
    cases=[[m,n,p,u,v,w] for m,n,p in ((1,3,5),(4,6,5),(7,4,6),(9,9,9))
           for u,v,w in product(range(11),repeat=3)]
    cases+=[[rng.randrange(1,9) for _ in range(3)]+[rng.randrange(1,15) for _ in range(3)]
            for _ in range(400)]
    cases+=[[32]*6,[16,16,16,19,70,7],[5]*6]
    values=node("""
for(let args of inp){
  const t=d.plan(...args);
  out([t.count,t.used,Array.from({length:t.count},(_,i)=>d.choose(t,i))])
}""",cases)
    assert len(values)==len(cases)
    total=0
    for args,(k,used,code) in zip(cases,values):
        m,n,p,u,v,w=args
        assert k==slower(*args),(args,k,slower(*args))
        assert all(0<=a<m and 0<=b<n and 0<=c<p for a,b,c in code)
        assert len({tuple(x) for x in code})==k
        obs=[len({(e[i],e[j]) for e in code}) for i,j in ((0,1),(1,2),(0,2))]
        assert obs==used and all(x<=y for x,y in zip(used,(u,w,v)))
        total+=k
    assert [r[0] for r in values[-3:]]==[164,80,9]
    print('Compared to decreasing-list search for',len(cases),'cases and checked',total,'messages')
    five=node("out(d.optimalFive)")[0]
    assert len(five)==164
    assert len({tuple(r['parts']) for r in five})==164
    for r in five:
        a,b,c=(r[i] for i in 'abc')
        assert 0<=min(a,b,c) and max(a,b,c)<6
        assert (a<5 and min(b,c)<4) or (a==5 and max(b,c)<2)
        assert [int(x,2) for x in r['tracks']]==[a,b,c]
        assert r['parts']==[''.join(z) for z in zip(*r['tracks'])]
        assert r['reports']==[[e[i]+e[j] for e in r['parts']] for i,j in ((0,1),(1,2),(0,2))]
    assert [len({tuple(r['reports'][j]) for r in five}) for j in range(3)]==[32,32,32]

    summary=node("""
const eq=(t,s)=>{if(!t)throw Error(s)};
for(let n=1;n<=12;n++){
  let checked=0,decoded=0;
  for(let a=0;a<=24;a++)for(let b=0;b<=24;b++)for(let c=0;c<=24;c++){
    const budget=[a,b,c],t=d.optimum(budget,n),r=d.schedule(budget,n);
    // Rotate the three tracks. This runs the width scan with another pair fixed.
    const rotated=d.optimum([b,c,a],n);
    eq(t.count===rotated.count,'cyclic invariance');
    eq(BigInt(t.count)>=r.wordCount,'simple code');
    eq(BigInt(t.count)**24n<=(1n<<BigInt(r.z*n)),'continuous upper bound');
    for(let j=0;j<3;j++){
      const cap=BigInt(t.caps[j]),bound=1n<<BigInt(n*budget[j]);
      eq(cap**12n<=bound&&(cap+1n)**12n>bound,'twelfth-root rounding');
      eq(t.used[j]<=t.caps[j],'budget');
    }
    // Check both ends of every block of the encoder, including all changes of shape.
    let prior,extent=0,first=null,L=0,R=0;
    const M=2**n;
    for(let x of t.groups){
      const {row,rows,B,C,size,offset}=x;
      eq(B<=M&&C<=M&&row+rows<=M&&offset===extent,'shape');
      eq(size>0&&size<=B*C&&B<=size&&C===Math.ceil(size/B),'cell count');
      if(prior){
        const y=prior;
        // The final occupied cell has B index (size-1)%B in the last column.
        const z=y.size-y.B*(y.C-1);
        eq(B<=y.B&&C<=y.C&&
          (C<y.C||size-B*(C-1)<=z),'containment');
      }
      if(!first)first=size;
      L+=rows*B;R+=rows*C;
      for(let k of [offset,offset+rows*size-1]){
        let [i,j,l]=d.choose(t,k);
        if(t.swap)[j,l]=[l,j];
        eq(i>=row&&i<row+rows&&j>=0&&j<B&&l>=0&&l<C,'decoding');
        eq(offset+(i-row)*size+l*B+j===k,'inverse');
        decoded++;
      }
      prior=x;
      extent+=rows*size;
    }
    const obs=t.swap?[R,first,L]:[L,first,R];
    eq(extent===t.count&&obs.every((v,i)=>v===t.used[i]),'report sizes');
    for(let k of [0,t.count-1]){
      const z=d.exactWord(t,k);
      eq(z.parts.length===n&&z.nums.every((x,j)=>x===parseInt(z.tracks[j],2)),'track');
      for(let j=0;j<n;j++){
        const bit=z.parts[j];
        eq(bit===z.tracks.map(p=>p[j]).join(''),'column');
        eq(z.reports[0][j]===bit[0]+bit[1]&&z.reports[1][j]===bit[1]+bit[2]&&
          z.reports[2][j]===bit[0]+bit[2],'pairs');
      }
    }
    checked++;
  }
  out([n,checked,decoded,d.optimum([12,12,12],n).count])
}""")
    assert sum(r[1] for r in summary)==187500
    assert [r[3] for r in summary]==[2,8,20,64,164,512,1380,4096,11300,32768,91654,262144]
    print('Exact solver across 187500 budget settings and',sum(r[2] for r in summary),'block endpoints')
    print('One bit per track pair per letter',*[r[3] for r in summary])



if __name__=='__main__':
    test_prices()
    test_budget()
    test_six()
    test_exact()
    print('All offline arithmetic tests passed')

