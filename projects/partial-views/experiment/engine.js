'use strict';
const InfoDemo = (() => {
  const letters = Array.from({length:8},(_,x)=>x);
  function bits(x,n=3){return x.toString(2).padStart(n,'0')}
  function pop(mask){let s=0;while(mask){s+=mask&1;mask>>>=1}return s}
  const members = (mask,n=8)=>Array.from({length:n},(_,x)=>x).filter(x=>mask&(1<<x));
  function plate(x,y){return x^y^((x>>2)&(y>>2)&(y>>1)&1)}
  function square(mask,op){
    let line=0; const a=members(mask);
    for(const x of a)for(const y of a)line|=1<<op(x,y);
    return pop(line)===pop(mask)
  }
  const kinds = {
    prefix:{names:['A','AB','ABC'],widths:[1,2,3],op:plate, fn: (a,b,c)=>[a,2*a+b,4*a+2*b+c]},
    pairs:{names:['AB','BC','AC'],widths:[2,2,2],op:(x,y)=>x^y,fn:(a,b,c)=>[2*a+b,2*b+c,2*a+c]},
    parity:{names:['A','B','A ⊕ C'],widths:[1,1,1],op:(x,y)=>x^y,fn:(a,b,c)=>[a,b,a^c]},
    mixed:{names:['A ⊕ B','B ⊕ C','ABC'],widths:[1,1,3],op:(x,y)=>x^y,fn:(a,b,c)=>[a^b,b^c,4*a+2*b+c]},
  };
  const powers = Array.from({length:9},(_,x)=>Array.from({length:81},(_,k)=>BigInt(x)**BigInt(k)));
  for(const m of Object.values(kinds)){
    m.reports=letters.map(x=>m.fn(x>>2,(x>>1)&1,x&1));
    m.all=Array.from({length:255},(_,k)=>{
      const mask=k+1, a=members(mask), count=m.names.map((_,i)=>new Set(a.map(x=>m.reports[x][i])).size);
      return {mask,n:a.length,num:powers[a.length][60],count,square:square(mask,m.op)};
    });
  }
  function optimize(key,prices){
    let top=[],num=0n,den=1n;
    for(const a of kinds[key].all){
      const d=prices.reduce((r,t,i)=>r*powers[a.count[i]][t],1n);
      const l=a.num*den,r=num*d;
      if(l>=r){
        if(l>r){top=[];num=a.num;den=d}
        top.push(a);
      }
    }
    const best=top[0],score=Math.log2(best.n)-prices.reduce((s,t,i)=>s+(t/60)*Math.log2(best.count[i]),0);
    return {masks:top.map(x=>x.mask),score, squares:top.filter(x=>x.square).length}
  }
  function blocks(best,x){
    const touching=best.masks.filter(s=>s&(1<<x));
    return {inner:touching.reduce((a,b)=>a&b,255),outer:touching.reduce((a,b)=>a|b,0),at:touching.length}
  }
  function sweep(key){
    const cuts=[];
    for(let t=0;t<=72;t++){
      const p=optimize(key,[t,t,t]),b=blocks(p,0);
      cuts.push({t,n:pop(b.outer),m:pop(b.inner),score:p.score});
    }
    return cuts;
  }
  function frac(a,d){
    if(!a)return '0';
    const gcd=(x,y)=>y?gcd(y,x%y):x;
    const k=gcd(Math.abs(a),d);
    return d===k?String(a/k):String(a/k)+'/'+String(d/k)
  }
  const observed=[[0,1],[1,2],[0,2]];
  // Budgets are in twelfths of a bit. Output rates are in twenty-fourths.
  function schedule(budget,n){
    const b=budget.map(x=>2*x);
    const bounds=[72,24+Math.min(...b),b[0]+b[1]+b[2]-Math.max(...b),(b[0]+b[1]+b[2])/2];
    const z=Math.min(...bounds);
    const values=[b[1],b[2],b[0]].map(x=>Math.max(0,z-x));
    let leftover=z-values.reduce((a,b)=>a+b,0);
    for(let i=0;i<3;i++){
      let d=Math.min(leftover,24-values[i]); values[i]+=d;leftover-=d;
    }
    const widths=values.map(h=>Math.floor(n*h/24));
    const K=widths.reduce((a,b)=>a+b,0);
    const costs=observed.map(([i,j])=>widths[i]+widths[j]);
    return {n,b,z,bounds,values,widths,K,costs,loss:n*z-24*K,wordCount:1n<<BigInt(K)}
  }
  function word(s,index){
    if(index<0n||index>=s.wordCount)throw new Error('The message index is outside the code.');
    const msg=s.K?bits(index,s.K):'';
    let k=0;
    const parts=Array.from({length:s.n},(_,j)=>s.widths.map(d=>j<d?msg[k++]:'0').join(''));
    return {parts, reports:observed.map(([a,b])=>parts.map(p=>p[a]+p[b]))}
  }
  // The Lean proof works for arbitrary finite sizes m, n, p. The page uses
  // m = n = p <= 4096, so all products and sums are exact safe integers.
  // Inputs u, v, w cap AB, AC, BC respectively. Swap B and C for a second pass.
  function plan(m,n,p,u,v,w){
    w=Math.min(w,n*p);
    let best={count:0,groups:[],caps:[u,w,v],used:[0,0,0]};
    if(!w||!m||!u||!v)return best;
    for(let swap=0;swap<2;swap++){
      const N=swap?p:n, P=swap?n:p, U=swap?v:u,V=swap?u:v;
      for(let a=Math.ceil(w/P);a<=N;a++){
        const g=Math.floor((w-1)/a),r=w-a*g;
        const q=Math.min(m,Math.floor(U/a)),h=Math.min(U,m*a)-q*a;
        const main=Math.min(q*g,V),z=V-main;
        const full=Math.min(q,Math.max(0,z-(h>r?g:0)));
        const bottom=h?Math.min(g,z-full):0;
        const count=a*main+r*full+h*bottom;
        if(count>best.count){
          best={m,n,p,a,g,r,q,h,main,full,bottom,swap,count,groups:[],caps:[u,w,v]};
        }
      }
    }
    if(!best.count)return best;
    const {a,g,r,q,h,main,full,bottom,swap,groups}=best;
    let row=0,offset=0,left=0,right=0;
    function group(rows,B,C,size=B*C){
      if(!rows||!size)return;
      // In a clipped rectangle the first size cells are read along B first.
      B=Math.min(B,size);
      C=Math.ceil(size/B);
      groups.push({row,rows,B,C,size,offset});
      offset+=rows*size;row+=rows;
      left+=B*rows;right+=C*rows;
    }
    group(full,a,g+1,w);
    if(g){
      group(Math.floor(main/g)-full,a,g);
      group(1,a,main%g);
    }
    group(1,h,bottom);
    best.used=swap?[right,groups[0].size,left]:[left,groups[0].size,right];
    if(offset!==best.count||row>m||best.used.some((t,i)=>t>best.caps[i]))
      throw new Error('Unexpected plan size');
    return best;
  }
  function choose(t,i){
    if(!Number.isSafeInteger(i)||i<0||i>=t.count)throw new Error('Message number outside the code');
    const e=t.groups.find(g=>i<g.offset+g.size*g.rows);
    const j=i-e.offset, a=e.row+Math.floor(j/e.size);
    const b=(j%e.size)%e.B,c=Math.floor((j%e.size)/e.B);
    return t.swap?[a,c,b]:[a,b,c];
  }
  // Exact floor of 2^(k/12) for 0 <= k <= 288, including integral exponents.
  const limits=Array.from({length:289},(_,k)=>{
    const target=1n<<BigInt(k);
    let x=Math.floor(2**(k/12));
    while(BigInt(x)**12n>target)x--;
    while(BigInt(x+1)**12n<=target)x++;
    return x;
  });
  function optimum(budget,n){
    const [ab,bc,ac]=budget.map(x=>limits[n*x]),m=2**n;
    return {...plan(m,m,m,ab,ac,bc),length:n};
  }
  function exactWord(t,i){
    const nums=choose(t,i),tracks=nums.map(a=>bits(a,t.length));
    const parts=Array.from({length:t.length},(_,j)=>tracks.map(c=>c[j]).join(''));
    const reports=observed.map(([x,y])=>parts.map(c=>c[x]+c[y]));
    return {nums,tracks,parts,reports};
  }


  // The sharp length-five code. A whole binary track is a number from 0 through 5.
  const optimalFive=[];
  for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++){
    if(a<5 ? (b>=4 && c>=4) : (b>=2 || c>=2))continue;
    const tracks=[a,b,c].map(t=>bits(t,5));
    const parts=Array.from({length:5},(_,i)=>tracks.map(t=>t[i]).join(''));
    const reports=observed.map(([j,k])=>parts.map(t=>t[j]+t[k]));
    optimalFive.push({a,b,c,tracks,parts,reports})
  }
  const edges=[[0,1],[0,2],[1,0],[1,2],[2,0],[2,1]];
  function six(mask){
    const a=members(mask,6).map(i=>edges[i]);
    const r=new Set(a.map(e=>e[0])).size,c=new Set(a.map(e=>e[1])).size;
    return {n:a.length,r,c,lhs:a.length**4,rhs:2*(r*c)**3}
  }
  function witness(n){
    const two=1n<<BigInt(n),size=two*BigInt(n+1), a=BigInt(2*n+1), b=two;
    return {n,size,a,b,lhs:size**4n,rhs:two*(a*b)**3n,left:(n+1)**4,right:(2*n+1)**3}
  }
  function pairWord(n,noisy,idx){
    const columns=bits(idx,n).split('').map(Number),rows=columns.map((c,j)=>j===noisy?1-c:2);
    return {rows,columns}
  }
  return {bits,pop,members,plate,square,kinds,optimize,blocks,sweep,frac,schedule,word,plan,choose,optimum,exactWord,optimalFive,edges,six,witness,pairWord}
})();
if(typeof module!=='undefined')module.exports=InfoDemo;

