'use strict';
// Vectors are arrays, a subspace is an array of spanning vectors.
// Polynomials are coefficient arrays, starting at the constant term.
// Only small prime fields are accepted. All calculations use exact integers.
const Recovery = (()=>{
  const arr=(n,f)=>Array.from({length:n},(_,i)=>f(i));
  const sum=a=>a.reduce((x,y)=>x+y,0);
  const demand=(yes,s)=>{if(!yes)throw Error(s)};
  function solver(p,r,observed) {
    demand(Number.isInteger(p)&&p>=2&&p<=101,'Choose a prime from 2 through 101.');
    for(let q=2;q*q<=p;q++) demand(p%q,'The modulus must be prime.');
    const n=r.length, N=observed.length, m=Math.max(...r.map(Math.abs),0);
    demand(n>=1&&n<=8&&r.every(x=>Number.isInteger(x)&&Math.abs(x)<=5),'Use 1 to 8 integer degree shifts, each from −5 through 5.');
    demand(N<=18,'At most 18 sites are supported.');
    const valid=x=>Number.isInteger(x)&&x>=0&&x<p;
    const mod=x=>(x%p+p)%p;
    const inv=a=>{a=mod(a);for(let u=1;u<p;u++)if(u*a%p===1)return u;throw Error('Noninvertible entry.')};
    const dot=(x,y)=>mod(sum(x.map((a,i)=>a*y[i])));
    const unit=(i,k=n)=>arr(k,j=>+(i===j));
    // Reduced row echelon form. Omit zero rows.
    function reduce(rows,k=n){
      const A=rows.map(v=>v.map(mod)), piv=[];
      for(let j=0;j<k;j++){
        const i=piv.length, h=A.findIndex((v,t)=>t>=i&&v[j]!==0);
        if(h<0)continue;
        [A[i],A[h]]=[A[h],A[i]];
        const u=inv(A[i][j]);
        A[i]=A[i].map(a=>a*u%p);
        for(let t=0;t<A.length;t++)if(t!==i&&A[t][j]){
          const b=A[t][j];
          A[t]=A[t].map((a,l)=>mod(a-b*A[i][l]));
        }
        piv.push(j);
      }
      return {B:A.slice(0,piv.length),piv};
    }
    function checkRows(A){
      demand(Array.isArray(A)&&A.length<=32&&A.every(v=>Array.isArray(v)&&v.length===n&&v.every(valid)),'Use at most 32 vectors of the stated size with entries in the field.');
      return reduce(A).B;
    }
    const basis=A=>reduce(A).B;
    const ortho=(A,k=n)=>{
      const {B,piv}=reduce(A,k);
      return arr(k,j=>j).filter(j=>!piv.includes(j)).map(j=>{
        const v=unit(j,k);
        piv.forEach((i,t)=>v[i]=mod(-B[t][j]));
        return v;
      });
    };
    const join=(A,B)=>basis([...A,...B]);
    const meet=(A,B)=>basis(ortho([...ortho(A),...ortho(B)]));
    const miss=(A,B)=>join(A,B).length-B.length; // both arguments in basis form
    const same=(A,B)=>A.length===B.length&&miss(A,B)===0;
    const sites=observed.map(([a,W])=>{
      demand(valid(a),'Each position must lie in the field.');
      return [a,checkRows(W)];
    });
    demand(new Set(sites.map(([a])=>a)).size===N,'Each measured position can occur once.');
    const zero=()=>[0], iszero=f=>f.length===1&&f[0]===0;
    const trim=f=>{while(f.length>1&&f[f.length-1]===0)f.pop();return f};
    const add=(f,g,b=1)=>trim(arr(Math.max(f.length,g.length),i=>mod((f[i]||0)+b*(g[i]||0))));
    const mul=(f,g)=>{
      const h=arr(f.length+g.length-1,()=>0);
      for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)h[i+j]=mod(h[i+j]+f[i]*g[j]);
      return trim(h);
    };
    const div=(f,g)=>{
      const q=arr(Math.max(1,f.length-g.length+1),()=>0), h=f.slice(), b=inv(g[g.length-1]);
      for(let i=h.length-g.length;i>=0;i--){
        q[i]=mod(h[i+g.length-1]*b);
        for(let j=0;j<g.length;j++)h[i+j]=mod(h[i+j]-g[j]*q[i]);
      }
      return [trim(q),trim(h)];
    };
    const gcd=(f,g)=>{
      while(!iszero(g))[f,g]=[g,div(f,g)[1]];
      if(iszero(f))return f;
      const u=inv(f[f.length-1]);
      return f.map(v=>v*u%p);
    };
    const evalAt=(f,a)=>f.reduceRight((s,c)=>mod(s*a+c),0);
    const read=(B,a)=>B.map(f=>f.map(g=>evalAt(g,a)));
    const mix=(B,c)=>arr(n,j=>B.reduce((f,g,i)=>add(f,g[j],c[i]),zero()));
    const vectorMix=(B,c)=>arr(n,j=>mod(sum(B.map((v,i)=>v[j]*c[i]))));
    const combinations=(V,k)=>ortho(arr(n,i=>V.map(v=>v[i])),k);
    // Impose the scalar equations for W(a) one at a time.
    function build(S) {
      const B=arr(n,i=>unit(i).map(x=>[x])), weights=r.map(x=>-x), log=[];
      for(const [a,W] of S)for(const l of ortho(W)){
        const v=read(B,a).map(x=>dot(l,x));
        let pivot=-1;
        for(let j=0;j<n;j++)if(v[j]&&(pivot<0||weights[j]<weights[pivot]))pivot=j;
        demand(pivot>=0,'A report added a redundant check.');
        const u=inv(v[pivot]);
        for(let j=0;j<n;j++)if(j!==pivot&&v[j])B[j]=B[j].map((f,i)=>add(f,B[pivot][i],-u*v[j]));
        B[pivot]=B[pivot].map(f=>mul(f,[mod(-a),1]));
        weights[pivot]++;
        log.push({a,l,v,pivot,weights:weights.slice()});
      }
      return {B,weights,log};
    }
    const whole=build(sites);
    const sorted=whole.weights.slice().sort((x,y)=>x-y);
    const cost=k=>sum(sorted.slice(0,k));
    const unique=k=>k===0||k===n||sorted[k-1]<sorted[k];
    const active=(obj,d)=>obj.B.filter((_,i)=>obj.weights[i]<=d);
    const measure=(Y,y,d)=>basis(read(active(Y,d),y));

    // Count distinct optimal values at a single point, as a decimal string.
    // Newly affordable directions split into the direct and erased parts
    // after quotienting by F at the preceding level.
    function countChoices(rows,k){
      if(!k)return '1';
      const j=rows.findIndex(t=>t.F.length>=k),t=rows[j],old=rows[j-1];
      const previous=old?old.F.length:0, a=t.E.length-(old?old.E.length:0);
      const b=t.L.length-previous, c=k-previous, Q=BigInt(p);
      demand(a>=0&&b>=0&&a+b===t.F.length-previous,'The two parts did not split.');
      function choose(d,i){
        if(i>d||i<0)return 0n;
        let x=1n,y=1n;
        for(let l=0;l<i;l++){
          x*=Q**BigInt(d)-Q**BigInt(l);y*=Q**BigInt(i)-Q**BigInt(l);
        }
        return x/y;
      }
      let count=0n;
      for(let l=0;l<=c;l++)count+=choose(a,l)*choose(b,c-l);
      demand((count===1n)===unique(k),'Count and uniqueness disagree.');
      return String(count);
    }
    function levels(y,P0) {
      demand(valid(y),'Choose a position in the field.');
      const P=checkRows(P0), k=P.length;
      const hit=sites.find(([a])=>a===y), erased=hit? build(sites.filter(([a])=>a!==y)):whole;
      const rows=[], witnesses=[], lifted=[];
      let bill=-m*k, alternative=-m*k+(hit?miss(P,hit[1]):0), naive=-m*k;
      // Grow the forced model, one independent value in P at a time.
      function keep(B,d,kind){
        const V=read(B,y);
        const C=ortho(ortho(P).map(l=>V.map(v=>dot(l,v))),B.length);
        for(const c of C){
          const x=vectorMix(V,c);
          if(basis([...witnesses,x]).length>witnesses.length){
            witnesses.push(x);
            lifted.push({x,f:mix(B,c),d,kind});
          }
        }
      }
      for(let d=-m;d<=N+m;d++){
        const B=active(whole,d),V=read(B,y),E=basis(V);
        const J=B.map(f=>f.map(g=>evalAt(g.slice(1).map((b,j)=>mod(b*(j+1))),y)));
        const D=basis(combinations(V,B.length).map(c=>vectorMix(J,c)));
        const L=measure(erased,y,d-1), F=join(E,L);
        demand(same(F,join(E,D))&&F.length===B.length,'The derivative and dimension checks disagree.');
        const I=meet(P,F),H=join(meet(P,E),meet(P,L));
        const loss=k-H.length, defect=I.length-H.length;
        bill+=loss;naive+=k-I.length;
        alternative+=miss(P,measure(erased,y,d));
        keep(B,d,'value');keep(active(erased,d-1),d,'erasure');
        demand(same(basis(witnesses),H),'Missing direction in the construction.');
        rows.push({d,E,D,L,F,H,loss,defect});
      }
      demand(bill===alternative&&k===lifted.length&&bill===sum(lifted.map(t=>t.d)),'The two prices disagree.');
      demand(naive<=bill,'Shortcut exceeded the true price.');
      if(hit)demand(bill-naive<=Math.min(miss(P,hit[1]),miss(hit[1],P)),'Shortcut gap exceeded local bound.');
      else demand(bill===naive,'A fresh point has no shortcut gap.');
      return {y,P,k,choices:countChoices(rows,k),hit:!!hit,rows,bill,naive,best:cost(k),unique:unique(k),lifted};
    }


    // Compute Plücker coordinates, cancel their common factor, and inspect
    // the leading degrees. The empty exterior product equals one.
    function height(B){
      let minors=new Map([[0,[1]]]);
      for(const f of B){
        const next=new Map();
        for(const [mask,v] of minors){
          let sign=1;
          for(let j=n-1;j>=0;j--){
            if(mask>>j&1){sign=-sign;continue}
            const h=mask|(1<<j);
            next.set(h,add(next.get(h)||zero(),mul(v,f[j]),sign));
          }
        }
        minors=next;
      }
      let h=-Infinity, c=zero();
      for(const [mask,v] of minors)if(!iszero(v)){
        h=Math.max(h,v.length-1-sum(r.filter((_,j)=>mask>>j&1)));
        c=gcd(c,v);
      }
      demand(Number.isFinite(h),'The model has dependent polynomial columns.');
      return {height:h-(c.length-1),factor:c};
    }
    // At a root of the common factor, join the values after removing
    // every loss of rank, one factor of X-a at a time.
    function specialize(F,a){
      demand(valid(a),'Choose a position in the field.');
      const B=F.slice();
      for(let t=0;;t++){
        const V=read(B,a), U=basis(V);
        if(U.length===B.length)return U;
        demand(t<=n*(N+2*m+1),'Too many divisions for this field and degree.');
        const c=combinations(V,B.length)[0];
        const q=c.findIndex(x=>x);
        B[q]=mix(B,c).map(f=>{
          const [u,v]=div(f,[mod(-a),1]);demand(iszero(v),'Factor did not divide.');return u;
        });
      }
    }
    function verify(B,target){
      const {height:h,factor}=height(B);
      const data=sites.map(([a,W])=>{
        const U=specialize(B,a);
        return {a,U,error:miss(U,W)};
      });
      const loss=sum(data.map(t=>t.error));
      demand(h+loss===target,'Cost does not equal the certificate.');
      return {B,h,loss,total:h+loss,factor,data};
    }
    function best(k) {
      demand(Number.isInteger(k)&&k>=0&&k<=n,'Rank out of range.');
      const B=arr(n,i=>i).sort((a,b)=>whole.weights[a]-whole.weights[b]).slice(0,k).map(i=>whole.B[i]);
      return verify(B,cost(k));
    }
    function forced(y,P){
      const L=levels(y,P), certificate=verify(L.lifted.map(t=>t.f),L.bill);
      demand(same(specialize(certificate.B,y),L.P),'Incorrect prescribed value.');
      return {...L,certificate};
    }
    return {p,n,m,r,sites,whole,sorted,cost,unique,levels,forced,best,specialize,basis,ortho,join,meet,miss,same};
  }
  return {solver};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Recovery;

