"use strict";
const assert = require("node:assert/strict");
const {compare}=require("./engine.js");
const fs=require("node:fs");
let num=0;
function t(A,B,ranks,equal) {
  const r=compare(A,B); num++;
  assert.deepEqual([r.A.rank,r.B.rank,r.shared.length,r.rank],ranks,A+" vs "+B);
  assert.equal(r.equal,equal,A+" vs "+B);
  return r;
}
const p=t("a=exp(1)\nb=exp(a)\nc=exp(a^2)\nd=b*c",
          "u=exp(1)\nv=exp(u+u^2)",[3,2,2,3],true);
assert.deepEqual(p.shared[1].A,[["A2","1"],["A3","1"]]);
t("u=log(12)\nr=exp(u/2)","t=log(3)\ns=2*exp(t/2)",[1,1,0,2],true);
t("x=log(4)\ny=log(16)\nz=exp(-x/4)","a=log(2)\nb=exp(a/2)/2",[1,1,1,1],true);
t("x=log(3/5)\na=exp(x/17)^17","q=3/5",[1,0,0,1],true);
t("x=log(9/6)\ny=log(2/3)\nz=x+y","z=log(1)",[1,0,0,1],true);
t("b=log(48)\nx=exp(b/4)","c=log(3)\ny=2*exp(c/4)",[1,1,0,2],true);
t("a=log(2)\nb=log(3)\nu=exp(a)\nv=exp(a*b)","c=log(6)\nu=exp(c-1)",[3,2,1,4],false);
t("x=log(5/7)\ny=exp(x)^-1","x=7/5",[1,0,0,1],true);
t("x=exp(0)\ny=exp(x-1)","x=1",[0,0,0,0],true);
t("x=exp(0.123456789123456789)","x=exp(123456789123456789/1000000000000000000)",[1,1,1,1],true);
t("x=-2^2+1","z=-3",[0,0,0,0],true);
t("x=2^-3+4^-2","z=3/16",[0,0,0,0],true);
t("x=exp(exp(1)/2)^2","z=exp(exp(1))",[2,2,2,2],true);
t("a=exp(1)\nb=exp(a)\nc=exp(b/a)","x=exp(1)\ny=exp(x-1)\nz=exp(y)",[3,3,3,3],true);
t("x=exp(1)\ny=exp((x^2-1)/(x-1))","a=exp(1)\nb=exp(a)*a",[2,2,2,2],true);
t("a=exp(1)\nb=exp(1/(a+1))\nc=exp(a/(a+1))\nd=b*c","x=exp(1)",[2,1,1,2],true);
t("a=log(2)\nb=exp((a^2-1)/(a+1))","y=exp(1)\nz=2/y",[2,1,1,2],true);
t("a=exp(1)\nb=exp(a)","x=exp(1)\ny=exp(x+1/10^32)",[2,2,2,2],false);
t("x=exp(1)\ny=exp(x)","z=log(7)\nu=exp(z^2)",[2,2,0,4],false);
t("x=exp(1)\ny=exp(x)\nw=exp(x+y)","",[3,0,0,3],null);
t("x=exp(1)\ny=exp(x)\na=exp(x^2-x)\nw=exp(1-x^2)","",[3,0,0,3],null);
t("constructor=1\nx=exp(constructor)","toString=exp(1)",[1,1,1,1],true);
t("a=exp(1)\nx=exp((a-1)^-1)","a=exp(1)\nx=exp(-(1/(1-a)))",[2,2,2,2],true);
let nBad=0;
for (const input of [
  "", "# only a comment","a=exp()","x=log(0)","x=log(-2)","x=log(2.5)","a=1\nx=log(a)",
  "a=log(3/0)","x=log(1000001)","x=log(1+1)","a=log(1/2/3)","a=exp(2)exp(3)","a=sin(3)",
  "a=2^0.3","a=1^33","a=2^-33","a=2^3^2","a=(1-1)^0","a=0^-1","a=0/0",
  "a=1/(exp(1+2)-exp(1)*exp(2))","x=log(3)\ny=1/(exp(x/2)^2-3)",
  "x=log(7)\ny=1/(exp(x/3)^3-7)","exp=1","log=2","a=1\na=2","x=x+1",
  "n=1e2","a=1;alert(1)","a=<b>","x={a:2}","x=((1)","b=4)",
  "x=constructor.constructor(1)()", "x=__proto__", "x="+"1+".repeat(200)+"1",
  "a="+"1".repeat(110), "a=exp(log(3)*10000000000)", "x=9999999999^32\ny=x^32",
  "a="+"exp(".repeat(52)+"1"+")".repeat(52), Array.from({length:33},(_,i)=>"x"+i+"=1").join("\n"),
]) { assert.throws(()=>compare(input,""),Error,input);nBad++; }
console.log(num+" exact examples and "+nBad+" invalid or oversized inputs passed.");
if (process.argv[2]==="--batch") {
  const records=JSON.parse(fs.readFileSync(0,"utf8"));
  const results=records.map(([A,B])=>compare(A,B));
  process.stdout.write(JSON.stringify(results));
}

