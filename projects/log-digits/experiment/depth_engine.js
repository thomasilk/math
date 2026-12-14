"use strict";
/* Arithmetic shared by the web page and the exhaustive Node check.
   All operations on numerical enclosures use BigInt. Positions and
   loop limits are small exact integers. The JSON data contain floors. */
function makeDepthEngine(pivots, orbit) {
  function need(test) {
    if (!test) throw new Error("The current bounds did not certify this choice.");
  }
  const pow = n => 10n**BigInt(n);
  const ceil = (u,v) => (u+v-1n)/v;
  const C = pow(48), T = pow(740), X = pow(88), R = pow(24);
  const digits = orbit.digits.split("").map(Number);
  const tails = orbit.tails.map(x=>BigInt(x));
  const seed = BigInt(orbit.seed);
  need(orbit.places===48 && pivots.width===740 && tails.length===digits.length+1);
  need(orbit.digits.startsWith(pivots.digits));
  const E = digits.map((a,k)=>tails[k+1]+BigInt(a+2)*C);
  E.forEach((f,k)=>{
    need(f>3n*C && f+1n<16n*C);
    need(tails[k+1]>seed+1n && 10000n*(seed+C-tails[k+1]-1n)>C);
  });
  function variants(d,b) {
    need(Number.isInteger(d)&&Number.isInteger(b)&&d>=0&&d<=12&&b>=0&&b<=2*d);
    const i = Math.ceil(b/2), j = Math.floor(b/2);
    const choices = [{kind:b%2?"adjacent":"equal",p:d-i,j,i}];
    if (b%2===0 && b>0 && b<2*d)
      choices.push({kind:"separated",p:d-j-1,j:j-1,i:j+1});
    if (d>0 && b===2*d)
      choices.push({kind:"odd",p:0,j:d-1,i:null});
    return choices;
  }
  function height(d,choice,k) {
    if (choice.kind==="odd") return 2*(choice.j+k)+1;
    return k<=choice.p ? 2*(d-k) : 2*(choice.j+k-choice.p-1)+1;
  }

  // Enclose products exp(x_p) ... exp(x_{k-1}) in units of 10^-48.
  const products = new Map();
  function slopes(p) {
    if (products.has(p)) return products.get(p);
    const L = [], H = [];
    L[p]=H[p]=C;
    for(let k=p;k<E.length;k++) {
      L[k+1] = (L[k]*E[k])/C;
      H[k+1] = ceil(H[k]*(E[k]+1n),C);
    }
    products.set(p,[L,H]);
    return [L,H];
  }

  // Enclose exp(u)-1 on [a,b]/X contained in [0,1]. All Taylor terms
  // are nonnegative. After term 64 the remainder is at most 3/65!,
  // less than one unit. Early exit uses sum_{k≥1}(1/(j+1))^k ≤ 1.
  function expm1(a,b) {
    need(0n<=a && a<=b && b<=X);
    let l=X,h=X,low=0n,high=0n;
    for(let j=1n;j<=64n;j++) {
      l=l*a/(j*X);
      h=ceil(h*b,j*X);
      low+=l; high+=h;
      if(h<=1n) break;
    }
    return [low,high+1n];
  }

  // The actual gap is in [a,b]/den at index p. While the digits
  // coincide it evolves by w -> exp(x_k)*(exp(w)-1).
  function firstDifference(p,a,b,den) {
    need(0n<a && a<=b && b<den);
    const [L,H]=slopes(p);
    let k=p, end=E.length, lo,hi;
    if (b*R<=den) {
      // For the linear gaps h_i, h_{i+1}=exp(x_i)h_i. Up to the last
      // h_k ≤ 1/R, h_i ≤ w_i ≤ h_i/(1-sum_{u<i}h_u) ≤ h_i*R/(R-1).
      // This follows from u ≤ exp(u)-1 ≤ u/(1-u). The factors exceed
      // three, so the sum of all preceding linear gaps is < h_i/2.
      while(k<end) {
        const m=Math.floor((k+end+1)/2);
        if (b*H[m]*R<=den*C) k=m;
        else end=m-1;
      }
      lo = a*L[k]*X/(den*C);
      hi = ceil(b*H[k]*R*X,den*C*(R-1n));
      need(hi*10000n<X);
    } else {
      lo=a*X/den; hi=ceil(b*X,den);
    }
    need(lo>0n);
    for(;k<E.length;k++) {
      const [u,v]=expm1(lo,hi);
      lo=E[k]*u/C;
      hi=ceil((E[k]+1n)*v,C);
      const diff=tails[k+1]-seed;
      const l=lo+(diff-1n)*(X/C),h=hi+(diff+1n)*(X/C);
      need(l>=0n && l/X===h/X);
      const change=Number(l/X);
      if(change>0) {
        const old=digits[k], next=old+change;
        need(old<next && next<=5);
        return {k,old,next};
      }
      need(hi<=X);
    }
    throw new Error("The table ends before a certified difference.");
  }
  function witness(choice,s) {
    const {j,kind,p}=choice;
    need(Number.isInteger(s)&&s>=9+2*p&&s<=584);
    const y=BigInt(pivots.pivots[j][kind]), x=BigInt(pivots.tails[p]);
    const den=pow(s), num=den*(x+1n)/y+2n;
    const a=num*y-den*(x+1n), b=num*(y+1n)-den*x;
    need(T<a && a<=b && b<5n*T);
    const cut=firstDifference(p,a,b,den*T);
    need(cut.k>=Math.min(256,Math.floor((s-9)/2)));
    return {num,den,s,cut};
  }
  return {variants,height,witness,digits};
}
if (typeof module!=="undefined" && module.exports) module.exports={makeDepthEngine};

