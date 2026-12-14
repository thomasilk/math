/* Offline interval encoder. Computations affecting digits use integers.
   The fixed point is t=2. User input is data and is never interpreted as code. */
'use strict';
const MessageLab = (() => {
  const MAX = 160;
  const U = 1000n;
  function plan(m, peek) {
    const p = [
      null, [5, [1147]], [29, [1506,1506]],
      peek ? [110,[1600,1600,1750]] : [111,[1750,1750,1750]],
      peek ? [371,[1900,1900,1900,1937]] : [374,[1937,1937,1937,1937]]
    ][m];
    if(!Number.isInteger(m) || !p) throw new RangeError("Choose an alphabet of 1 to 4 symbols.");
    const [B,v]=p;
    return {m,B,v,peek:!!peek && m>2,k:v.map((_,i)=>Math.floor((B-i)/m))};
  }

  /* Given l/D <= x <= h/D, bound D exp(x). Here D = 1000*2^bits.
     Evaluate the series at x/128 <= 1/16 and square seven times.
     Rounding is toward the outside. Once the upper term is <= 1,
     all remaining terms together contribute at most another unit.
     The fallback limit also works since D < 2^(bits+10). */
  function expInterval(l,h,D,bits) {
    if(l<0n || l>h || h>6n*D) throw new RangeError("The step is outside the checked domain.");
    let lo=D, hi=D, a=D, b=D;
    const y=128n*D;
    for(let j=1;j<=Math.ceil((bits+10)/4)+1;j++) {
      const r=BigInt(j)*y;
      a=a*l/r;
      b=(b*h+r-1n)/r;
      lo+=a; hi+=b;
      if(b<=1n)break;
    }
    hi+=1n;
    for(let j=0;j<7;j++){
      lo=lo*lo/D;
      hi=(hi*hi+D-1n)/D;
    }
    return [lo,hi];
  }
  function dec(z,r) {
    const s=z.toString().padStart(r+1,'0');
    return s.slice(0,-r)+'.'+s.slice(-r);
  }
  function fixed(l,h,D,r=12) {
    const a=10n**BigInt(r);
    return [dec(l*a/D,r),dec((h*a+D-1n)/D,r)];
  }
  function pass(input,p,bits) {
    const {m,v,k,B}=p, D=U<<BigInt(bits);
    const M=BigInt(m),width=M*D, starts=v.map(x=>BigInt(x)*(D/U));
    const steps=[],den=[1n];
    let l=2n*D,h=l;
    for(let i=0;i<input.length;i++) {
      const a=input[i],c=input[i+1]??0;
      if(l<starts[a] || h>starts[a]+width) throw Error("The current interval failed its check.");
      const [f,g]=expInterval(l,h,D,bits);
      const offset=BigInt(a+2)*D+starts[c];
      if(f<offset || g>offset+BigInt(k[a]+1)*width)return null;
      const left=(f-offset)/width,right=(g-offset)/width,cap=BigInt(k[a]);
      const j=left<cap ? left : cap;
      if(j!==(right<cap?right:cap))return null;
      const d=a+m*Number(j);
      const u=f-BigInt(d+2)*D,w=g-BigInt(d+2)*D;
      if(u<starts[c] || w>starts[c]+width || d>B || d%m!==a)
        throw Error("The new interval failed its check.");
      den.push(den[i]*BigInt(d+2));
      steps.push({a,c,d,j:Number(j),x:fixed(l,h,D),e:fixed(f,g,D),next:fixed(u,w,D),
        start:dec(BigInt(v[a]),3),to:dec(BigInt(v[c]),3),end:dec(BigInt(v[c]+1000*m),3)});
      l=u;h=w;
    }
    /* With zero in place of the remaining tail, the error is
       at most 6 times the product of the individual Lipschitz constants. */
    const error=den.slice(1).map(q=>{
      let n=0, t=6n;
      while(10n*t<=q){t*=10n;n++;}
      return {q:q.toString(),n};
    });
    return {steps,error,bits,p,digits:steps.map(s=>s.d)};
  }
  function run(input,m=4,peek=true) {
    const p=plan(m,peek);
    if(!Array.isArray(input)||input.length>MAX||!input.length)
      throw new RangeError("Enter 1 to "+MAX+" symbols.");
    for(const i of input)
      if(!Number.isInteger(i)||i<0||i>=m)throw new RangeError("Each symbol must be between 0 and "+(m-1)+".");
    for(let bits=96+9*input.length;bits<=5400;bits+=512) {
      const v=pass(input,p,bits);
      if(v)return v;
    }
    throw Error("A boundary comparison is still undecided at high precision. Try a shorter message.");
  }
  function residues(text,m) {
    const s=text.trim().replace(/\s+/g,'');
    if(!/^[0-3]+$/.test(s)||[...s].some(i=>Number(i)>=m))
      throw Error("Use symbols from 0 to "+(m-1)+" and optional spaces.");
    return [...s].map(Number);
  }
  function utf(text) {
    const bs=new TextEncoder().encode(text);
    if(bs.length>MAX/4)throw Error("This text occupies "+bs.length+" bytes. Please use up to "+MAX/4+" UTF-8 bytes.");
    if(!bs.length)throw Error("Enter some text or choose an example.");
    const letters=[];
    for(const b of bs)for(let i=6;i>=0;i-=2)letters.push((b>>i)&3);
    if(fromUTF(letters)!==text)throw Error("The text contains an incomplete Unicode character.");
    return letters;
  }
  function fromUTF(a) {
    if(a.length%4)throw Error("Each UTF-8 byte needs four digits.");
    const bs=new Uint8Array(a.length/4);
    for(let i=0;i<a.length;i++)bs[i>>2]=bs[i>>2]*4+a[i];
    try { return new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(bs); }
    catch(_) { throw Error("The remainders do not form valid UTF-8."); }
  }
  function recover(digits,m,asText=false) {
    if(!digits.length)throw Error("Enter some written digits.");
    if(digits.length>MAX)throw Error("Use at most "+MAX+" written digits.");
    const a=digits.map(d=>{
      if(!Number.isSafeInteger(d)||d<0||d>999999)throw Error("Each written digit must be an integer between 0 and 999999.");
      return d%m;
    });
    if(asText && m!==4)throw Error("Use four symbols for UTF-8.");
    return asText ? fromUTF(a) : a.join('');
  }
  function parse(str) {
    const raw=str.trim().split(/[\s,]+/);
    if(!raw.every(s=>/^\d{1,6}$/.test(s)))throw Error("Separate nonnegative digits of up to six places with spaces.");
    return raw.map(Number);
  }
  return {plan,run,utf,fromUTF,residues,parse,recover,MAX,expInterval};
})();
if(typeof module!=='undefined' && module.exports)module.exports=MessageLab;

