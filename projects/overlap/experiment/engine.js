/* Exact arithmetic for the accompanying experiment.
   CommonJS export for command line tests. No external dependencies.
   Source strings are parsed as data. Nothing executes the user's text.
   The pencil-and-paper justification and scope are in the accompanying note. */
const ExpOverlap = (() => {
  "use strict";
  const zero = [0n, 1n], one = [1n, 1n], neg = a => [-a[0], a[1]];
  const label = a => a[1] === 1n ? String(a[0]) : a[0]+"/"+a[1];
  const abs = n => n < 0n ? -n : n;
  const integral = a => a[1] === 1n;
  const bound = 1n << 4096n;
  const costError = "This input exceeds the exact arithmetic limit. Try fewer calls or a smaller expression.";
  function check(ok, msg = costError) { if (!ok) throw new Error(msg); }
  function gcd(a,b) {
    while (b !== 0n) [a,b] = [b,a%b];
    return a;
  }
  function rat(n,d = 1n) {
    check(d !== 0n, "Division by zero.");
    if (n === 0n) return zero;
    if (d < 0n) { n = -n; d = -d; }
    const g = gcd(abs(n), d);
    n /= g; d /= g;
    check(abs(n) < bound && d < bound);
    return [n,d];
  }
  const sum = (a,b) => rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul = (a,b) => rat(a[0]*b[0],a[1]*b[1]);
  const reciprocal = a => rat(a[1],a[0]);
  const same = (a,b) => a[0] === b[0] && a[1] === b[1];
  const unit = (key, v=one) => v[0] ? new Map([[key,v]]) : new Map();
  function bump(x, k, v) {
    if (v[0] === 0n) return;
    const t = x.has(k) ? sum(x.get(k),v) : v;
    if (t[0]) x.set(k,t); else x.delete(k);
  }
  function addScaled(a,b,k=one) {
    const out = new Map(a);
    for (const [x,v] of b) bump(out,x,mul(k,v));
    return out;
  }
  function scale(x,r) {
    const out = new Map();
    if (r[0]) for (const [k,v] of x) out.set(k,mul(v,r));
    return out;
  }
  const encode = v => Array.from(v, ([k,q]) => [k,label(q)]);
  const sorted = entries => Array.from(entries).sort(([k],[j]) => k < j ? -1 : k > j ? 1 : 0);
  function keyOf(v) { return sorted(v).map(([k,r]) => k+"^"+label(r)).join(" "); }

  // Rows retain the linear combination of original rows that produced them.
  // A non-null answer expresses the proposed row in terms of retained rows.
  class Space {
    constructor(spend) { this.rows = []; this.spend = spend; }
    add(vector, name) {
      let v = new Map(vector), witness = unit(name);
      for (const {pivot,row,combo} of this.rows) {
        if (!v.has(pivot)) continue;
        const q = neg(v.get(pivot));
        this.spend(1+row.size+combo.size);
        v = addScaled(v,row,q);
        witness = addScaled(witness,combo,q);
      }
      if (!v.size) {
        witness.delete(name);
        return scale(witness,neg(one));
      }
      const [pivot,c] = v.entries().next().value;
      const inv = reciprocal(c);
      this.rows.push({pivot,row:scale(v,inv),combo:scale(witness,inv)});
      return null;
    }
  }

  // Letters r, l and x stand for prime radicals, log(prime), and exp(basis).
  // Only radical exponents are reduced modulo 1. The integer parts move
  // into the rational coefficient. Logs have integral Laurent exponents.
  class Field {
    constructor(spend) {
      this.spend=spend;
      this.monomials=new Map([["",new Map()]]);
      this.one=unit("");
    }
    monomial(powers,q=one) {
      let c=q;
      const norm = new Map();
      for (let [k,r] of powers) {
        if (k[0]==="r") {
          const p=BigInt(k.slice(1));
          const a=r[0]/r[1]-(r[0]%r[1] < 0n ? 1n : 0n);
          check(abs(a)<=4096n);
          if (a) c=mul(c, a>0n ? rat(p**a) : rat(1n,p**(-a)));
          r=rat(r[0]-a*r[1],r[1]);
        } else if (k[0]==="l") check(integral(r));
        if (r[0]) norm.set(k,r);
      }
      const code = keyOf(norm);
      if (!this.monomials.has(code)) {
        check(this.monomials.size<15000);
        this.monomials.set(code,norm);
      }
      return [code,c];
    }
    product(p,q) {
      if (p===this.one) return q;
      if (q===this.one) return p;
      const out = new Map();
      this.spend(1+p.size*q.size);
      for (const [k,a] of p) for (const [j,b] of q) {
        if (!k || !j) bump(out,k||j,mul(a,b));
        else {
          const v=addScaled(this.monomials.get(k),this.monomials.get(j));
          const [code,c]=this.monomial(v, mul(a,b));
          bump(out,code,c);
        }
        check(out.size<=320);
      }
      return out;
    }
    constant(v) { return {n:unit("",v),d:this.one}; }
    letter(k) { return {n:unit(...this.monomial(unit(k))),d:this.one}; }
    fraction(n,d=this.one) {
      check(d.size, "Division by zero.");
      check(n.size<=320 && d.size<=320);
      if (!n.size) return this.constant(zero);
      if (d===this.one) return {n,d};
      if (d.size===1) {
        const [k,r]=d.entries().next().value;
        const inv=unit(...this.monomial(scale(this.monomials.get(k),neg(one)),reciprocal(r)));
        return {n:this.product(n,inv),d:this.one};
      }
      const code = sorted(d)[0][0];
      const u=reciprocal(d.get(code));
      n=scale(n,u); d=scale(d,u);
      if (n.size===d.size && n.has(code) && !addScaled(n,d,neg(n.get(code))).size)
        return this.constant(n.get(code));
      return {n,d};
    }
    plus(a,b,q=one) {
      if (a.d===b.d) return this.fraction(addScaled(a.n,b.n,q),a.d);
      return this.fraction(addScaled(this.product(a.n,b.d),this.product(b.n,a.d),q),
                           this.product(a.d,b.d));
    }
    times(a,b) { return this.fraction(this.product(a.n,b.n),this.product(a.d,b.d)); }
    divide(a,b) { return this.fraction(this.product(a.n,b.d),this.product(a.d,b.n)); }
    power(a,m) {
      check(a.n.size || m!==0, "Zero to the zeroth power is excluded.");
      let out=this.constant(one);
      if (m<0) { a=this.divide(out,a); m=-m; }
      while (m) {
        if (m%2===1) out=this.times(out,a);
        m=Math.floor(m/2);
        if (m) a=this.times(a,a);
      }
      return out;
    }
    equal(a,b) { return !addScaled(this.product(a.n,b.d),this.product(b.n,a.d),neg(one)).size; }
    // Clear one copy of each distinct denominator across the entire list.
    // A common nonzero multiple cannot change a Q-linear relation.
    solve(basis,candidate) {
      const list=[...basis,["?",candidate]];
      const denom = new Map();
      const tagged=list.map(([k,f]) => {
        const tag=f.d===this.one ? "" : keyOf(f.d);
        if (tag) denom.set(tag,f.d);
        return [k,f.n,tag];
      });
      const sp=new Space(this.spend);
      for (let [k,v,tag] of tagged) {
        for (const [name,d] of denom) if (name!==tag) v=this.product(v,d);
        const solution=sp.add(v,k);
        if (k==="?") return solution;
        check(solution===null, "Internal basis invariant failed.");
      }
      throw new Error("Internal empty solve.");
    }
    // A real rational power has one positive value, so there is no phase ambiguity.
    expOf(direction) {
      const powers=new Map();
      for (const [k,v] of direction) powers.set(k[0]==="l" ? "r"+k.slice(1) : k,v);
      return {n:unit(...this.monomial(powers)),d:this.one};
    }
  }


  function factor(n) {
    const result=new Map();
    for (let p=2;p*p<=n;p++) {
      while (n%p===0) {
        bump(result,"l"+p,one);
        n/=p;
      }
    }
    if (n>1) bump(result,"l"+n,one);
    return result;
  }
  function parse(source,side,primes) {
    check(typeof source==="string" && source.length<=2400,"Use at most 2,400 characters on each side.");
    const rows=[],defined=new Set();
    for (const [index,raw] of source.split(/\r?\n/).entries()) {
      const line=raw.split("#")[0].trim();
      if (!line) continue;
      const location=side+" line "+(index+1);
      const fail=msg=>{throw new Error(location+". "+msg);};
      if (line.length>360 || rows.length>=32) fail("Use at most 32 lines and 360 characters per line.");
      const tokens=[];
      const lex=/[A-Za-z][A-Za-z0-9_]*|[0-9]+(?:\.[0-9]+)?|[^\s]/g;
      for (const m of line.matchAll(lex)) tokens.push({t:m[0],i:m.index});
      if (tokens.length>144) fail("The line has too many operations.");
      let p=0;
      const peek=()=>p<tokens.length ? tokens[p].t : "";
      function next() { if (!peek()) fail("Expected more input."); return tokens[p++].t; }
      function want(t) { if (peek()!==t) fail("Expected ‘"+t+"’."); next(); }
      const ident=t=>/^[A-Za-z][A-Za-z0-9_]{0,23}$/.test(t);
      const name=next();
      if (!ident(name) || ["exp","log"].includes(name)) fail("Begin with a name such as a or cost2.");
      if (defined.has(name)) fail("Use a new name for this line.");
      want("=");
      function literal() {
        const t=peek();
        if (!/^[0-9]{1,7}$/.test(t) || Number(t)<1 || Number(t)>1000000)
          fail("Use log(N) or log(N/D) with positive integers up to 1,000,000.");
        next(); return Number(t);
      }
      function primary() {
        const start=tokens[p]?.i;
        const t=next();
        if (t==="(") {const a=expression(); want(")"); return a;}
        if (t==="exp" || t==="log") {
          want("(");
          const before=tokens[p-1].i+1;
          let a,vec;
          if (t==="exp") a=expression();
          else {
            vec=factor(literal());
            if (peek()==="/") {next();vec=addScaled(vec,factor(literal()),neg(one));}
            if (peek()!==")") fail("Only log(N) and log(N/D) of positive integer literals are supported.");
            for (const k of vec.keys()) primes.add(k);
          }
          const inside=line.slice(before,tokens[p]?.i).trim();
          want(")");
          const text=line.slice(start,tokens[p-1].i+1);
          return {op:t,a,vec,text,dir:t==="exp" ? inside : text};
        }
        if (/^[0-9]/.test(t)) {
          if (t.length>100) fail("Use at most 100 characters in a single number.");
          const [a,b=""]=t.split(".");
          return {op:"const",q:rat(BigInt(a+b),10n**BigInt(b.length))};
        }
        if (!ident(t) || !defined.has(t)) fail("Use an earlier name, a number, parentheses, exp or log. Found ‘"+t+"’.");
        return {op:"var",name:t};
      }
      function signed() {
        if (peek()==="-" || peek()==="+") {
          const minus=next()==="-", a=signed();
          return minus ? {op:"neg",a} : a;
        }
        let a=primary();
        if (peek()==="^") {
          next();
          const sign=peek()==="-" ? (next(),-1) : peek()==="+" ? (next(),1) : 1;
          const m=next();
          if (!/^[0-9]{1,2}$/.test(m) || Number(m)>32) fail("Powers use a signed integer from −32 through 32.");
          a={op:"^",a,m:sign*Number(m)};
        }
        return a;
      }
      function term() {
        let a=signed();
        while (["*","/"].includes(peek())) a={op:next(),a,b:signed()};
        return a;
      }
      function expression() {
        let a=term();
        while (["+","-"].includes(peek())) a={op:next(),a,b:term()};
        return a;
      }
      const ast=expression();
      if (peek()) fail("Unexpected ‘"+peek()+"’. Use * for multiplication.");
      rows.push({name,ast,location});
      defined.add(name);
    }
    return rows;
  }
  function compare(A,B) {
    let budget=150000;
    const spend=n=>{budget-=n;check(budget>=0);};
    const field=new Field(spend), primes=new Set();
    const data=[parse(A,"A",primes),parse(B,"B",primes)];
    check(data[0].length+data[1].length, "Enter at least one assignment.");
    check(primes.size<=24,"Use at most 24 different primes in logs.");
    // Auxiliary logs allow a common coordinate system. They are not counted
    // in either recipe unless their directions are supplied by actual calls.
    const basis=new Map(),axes=new Map();
    for (const k of Array.from(primes).sort((a,b)=>Number(a.slice(1))-Number(b.slice(1)))) {
      basis.set(k,field.letter(k)); axes.set(k,"log("+k.slice(1)+")");
    }
    let n=0,total=0;
    const combined=new Space(spend), shared=[];
    function run(side,rows) {
      const env=new Map(), calls=[], local=new Space(spend);
      let last=null;
      for (const {name,ast,location} of rows) {
        function read(node) {
          spend(1);
          const {op}=node;
          if (op==="const") return field.constant(node.q);
          if (op==="var") return env.get(node.name);
          if (op==="neg") return field.times(field.constant(neg(one)),read(node.a));
          if (op==="^") return field.power(read(node.a),node.m);
          if (op==="exp" || op==="log") {
            let arg,dir,answer;
            if (op==="log") {
              dir=node.vec;
              const v=new Map();
              for (const [k,q] of dir) bump(v,field.monomial(unit(k))[0],q);
              answer=field.fraction(v);
            } else arg=read(node.a);
            check(++total<=48,"Use at most 48 exp and log calls across both sides.");
            const id=side+(calls.length+1);
            if (op==="exp") {
              dir=field.solve(basis,arg);
              if (dir===null) {
                const k="x"+(++n);
                basis.set(k,arg); axes.set(k,id); dir=unit(k);
              }
              answer=field.expOf(dir);
            }
            const rel=local.add(dir,id);
            calls.push({id,name,op,text:node.text,direction:node.dir,
                        coordinates:encode(dir),depends:rel===null ? null : encode(rel)});
            if (rel===null) {
              const whole=combined.add(dir,id);
              if (whole!==null) {
                check(side==="B","Internal overlap invariant failed.");
                const left=new Map(), right=unit(id);
                for (const [tag,c] of whole) {
                  if (tag[0]==="A") left.set(tag,c); else bump(right,tag,neg(c));
                }
                check(left.size>0,"Internal overlap witness failed.");
                shared.push({A:encode(left),B:encode(right)});
              }
            }
            return answer;
          }
          const a=read(node.a), b=read(node.b);
          if (op==="+") return field.plus(a,b);
          if (op==="-") return field.plus(a,b,neg(one));
          if (op==="*") return field.times(a,b);
          if (op==="/") return field.divide(a,b);
          throw new Error("Unexpected operation.");
        }
        try {last=read(ast); env.set(name,last);}
        catch(e) {throw new Error(location+". "+e.message);}
      }
      return {details:{side,rank:local.rows.length,calls,last:rows.at(-1)?.name || null},value:last};
    }
    const a=run("A",data[0]), b=run("B",data[1]);
    const equal=a.value && b.value ? field.equal(a.value,b.value) : null;
    const rank=combined.rows.length;
    check(a.details.rank+b.details.rank===rank+shared.length,"Internal dimension invariant failed.");
    return {A:a.details,B:b.details,rank,shared,equal,axes:[...axes]};
  }
  return Object.freeze({compare});
})();
if (typeof module!=="undefined" && module.exports) module.exports=ExpOverlap;

