/* Run after python difference_check.py, or pass the digest from that run.
   This checks the exact browser engine for all attainable decimal scales. */
"use strict";
const fs=require("node:fs");
const path=require("node:path");
const assert=require("node:assert/strict");
const hash=require("node:crypto").createHash("sha256");
const data=require("./pivots.json"), orbit=require("./forward.json");
const t=require("./depth_engine.js").makeDepthEngine(data,orbit);
let count=0, shapes=0, byMin=Infinity, byMax=0;
for(let d=0;d<=12;d++) {
  let seen=new Set();
  for(let b=0;b<=2*d;b++) for(const choice of t.variants(d,b)) {
    const {kind,p}=choice;
    let arr=[];
    for(let k=0;k<60;k++) {
      const n=t.height(d,choice,k);
      arr.push(n);
      assert.equal(Math.ceil(n/2),Math.max(d-k,k+b-d));
    }
    assert.ok(!seen.has(arr.join(",")));
    seen.add(arr.join(","));
    shapes++;
    for(let s=9+2*p;s<=584;s++) {
      const res=t.witness(choice,s);
      const {k,old,next}=res.cut;
      assert.equal(old,Number(orbit.digits[k]));
      assert.ok(old<next && next<=5);
      assert.ok(k>=Math.min(256,Math.floor((s-9)/2)));
      byMin=Math.min(k,byMin); byMax=Math.max(k,byMax);
      hash.update([d,b,kind,p,s,k,old,next].join(",")+"\n");
      count++;
    }
  }
  assert.equal(seen.size,3*d+1);
  console.log("Depth",d,"through",count,"ratios.");
}
assert.equal(shapes,247);
assert.equal(count,140532);
console.log("Shortest and longest common prefixes",byMin,byMax);
const answer=hash.digest("hex");
console.log("SHA-256 of comparison rows",answer);
const expected=process.argv[2] || fs.readFileSync(path.join(__dirname,"../checks/differences-arb.log"),"utf8").match(/SHA-256 of comparison rows (\w{64})/)[1];
assert.equal(answer,expected);
console.log("All outcomes agree with the independent Arb calculation.");

