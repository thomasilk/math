//! Combine two Lean 4 export streams and write only the extension.
//!
//! The first stream is copied verbatim by the calling script. It is
//! read here only to index its declarations, names, levels and expressions.
//! The second stream consists of ordinary Lean theorems beginning with
//! one implication. We only add applications of those theorems to an
//! existing closed proof. No type checking is delegated to this program.
//! The entire concatenated export must be accepted by an independent kernel.
//!
//! Supports the version 3.1.0 export format used by the included scripts.
//! Panics on incompatible input. Use the pinned files documented in README.

use serde_json::{json, Value};
use std::collections::HashMap;
use std::fs;
use std::io::{self, BufRead, BufWriter, Write};

const PROOF: &str =
    "OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq";

fn id(v: &Value) -> u32 {
    u32::try_from(v.as_u64().unwrap()).unwrap()
}
fn num(n: usize) -> u32 { u32::try_from(n).unwrap() }
fn key(v: &Value) -> Vec<u8> { serde_json::to_vec(v).unwrap() }

// A primitive is interned after reindexing its children. As in Lean,
// expression equality is modulo alpha conversion. Maps use exact key
// equality, not just a hash.
type Symbols = HashMap<Vec<u8>, u32>;
fn symbol(map: &mut Symbols, record: &Value, first: u32) -> (u32, bool) {
    let next = first + num(map.len());
    let idx = *map.entry(key(record)).or_insert(next);
    (idx, idx == next)
}

// Expr nodes number in the tens of millions. Lean's BEq Expr (Expr.eqv)
// ignores binder names and annotations. De Bruijn indices and types are
// retained. Indirect arrays and literal strings are interned separately.
type ExprKey = [u32; 5];
fn expr_key(v: &Value, payloads: &mut Symbols) -> ExprKey {
    let obj = v.as_object().unwrap();
    assert_eq!(obj.len(), 1);
    let (tag, x) = obj.iter().next().unwrap();
    match tag.as_str() {
        "bvar" => [1,id(x),0,0,0],
        "sort" => [2,id(x),0,0,0],
        "const" => [3,id(&x["name"]),symbol(payloads,&x["us"],0).0,0,0],
        "app" => [4,id(&x["fn"]),id(&x["arg"]),0,0],
        "lam" | "forallE" => {
            let k = if tag == "lam" {5} else {6};
            [k,0,id(&x["type"]),id(&x["body"]),0]
        }
        "letE" => {
            [7,0,id(&x["type"]),id(&x["value"]),id(&x["body"])]
        }
        "proj" => [9,id(&x["typeName"]),id(&x["idx"]),id(&x["struct"]),0],
        "natVal" => [10,symbol(payloads,x,0).0,0,0,0],
        "strVal" => [11,symbol(payloads,x,0).0,0,0,0],
        _ => panic!("unrecognized expression {v}"),
    }
}

// Reference maps for the second stream. Names and levels have an
// implicit 0 element. Expressions start at zero explicitly.
struct References { names: Vec<u32>, levels: Vec<u32>, exprs: Vec<u32> }
impl References {
    fn new() -> Self {
        Self { names: vec![0], levels: vec![0], exprs: vec![] }
    }
    fn remap(&self, v: &mut Value) {
        fn rewrite(v: &mut Value, refs: &[u32]) {
            *v = Value::from(refs[id(v) as usize]);
        }
        fn array(v: &mut Value, refs: &[u32]) {
            for item in v.as_array_mut().unwrap() { rewrite(item,refs); }
        }
        fn decl(v: &mut Value, refs: &References) {
            let obj = v.as_object_mut().unwrap();
            for (k,item) in obj {
                match k.as_str() {
                    "name" | "induct" | "ctor" => rewrite(item,&refs.names),
                    "all" | "levelParams" | "ctors" => array(item,&refs.names),
                    "type" | "value" | "rhs" => rewrite(item,&refs.exprs),
                    "rules" => {
                        for r in item.as_array_mut().unwrap() { decl(r,refs); }
                    }
                    "isUnsafe" | "hints" | "safety" | "kind" | "numParams"
                    | "numIndices" | "numNested" | "isRec" | "isReflexive"
                    | "cidx" | "numFields" | "numMotives" | "numMinors"
                    | "k" | "nfields" => (),
                    _ => panic!("unrecognized declaration field {k}"),
                }
            }
        }
        for (tag,x) in v.as_object_mut().unwrap() {
            match tag.as_str() {
                "in" | "il" | "ie" => (),
                "str" | "num" => rewrite(&mut x["pre"], &self.names),
                "param" => rewrite(x,&self.names),
                "succ" | "sort" => rewrite(x,&self.levels),
                "max" | "imax" => array(x,&self.levels),
                "bvar" | "natVal" | "strVal" => (),
                "const" => {
                    rewrite(&mut x["name"],&self.names);
                    array(&mut x["us"],&self.levels);
                }
                "app" => {
                    rewrite(&mut x["fn"],&self.exprs);
                    rewrite(&mut x["arg"],&self.exprs);
                }
                "lam" | "forallE" | "letE" => {
                    rewrite(&mut x["name"],&self.names);
                    rewrite(&mut x["type"],&self.exprs);
                    rewrite(&mut x["body"],&self.exprs);
                    if tag == "letE" { rewrite(&mut x["value"],&self.exprs); }
                }
                "proj" => {
                    rewrite(&mut x["typeName"],&self.names);
                    rewrite(&mut x["struct"],&self.exprs);
                }
                "axiom" | "def" | "thm" | "opaque" | "quot" => decl(x,self),
                "inductive" => {
                    for (field,block) in x.as_object_mut().unwrap() {
                        assert!(matches!(field.as_str(),"types"|"ctors"|"recs"));
                        for d in block.as_array_mut().unwrap() { decl(d,self); }
                    }
                }
                _ => panic!("unrecognized entry {tag}"),
            }
        }
    }
    fn append(&mut self, k: &str, old: u32, new: u32) {
        let refs = match k {
            "in" => &mut self.names,
            "il" => &mut self.levels,
            "ie" => &mut self.exprs,
            _ => unreachable!()
        };
        assert_eq!(old, num(refs.len()),"nonconsecutive client reference");
        refs.push(new);
    }
}

struct Table {
    names: Symbols,
    levels: Symbols,
    payloads: Symbols,
    exprs: HashMap<ExprKey,u32>,
    // Use the first inductive type as key for a whole inductive block.
    // Common declarations must agree in all fields after reindexing.
    decls: HashMap<u32,Vec<u8>>,
    clients: HashMap<u32,u32>,
    forall_bodies: HashMap<u32,u32>,
    skipped: usize,
}
impl Table {
    fn new() -> Self {
        Self {
            names: Symbols::new(), levels: Symbols::new(), payloads: Symbols::new(),
            exprs: HashMap::with_capacity(41_000_000), decls: HashMap::new(),
            clients: HashMap::new(), forall_bodies: HashMap::new(), skipped: 0,
        }
    }
    fn locate(&self, path: &str) -> u32 {
        let mut prefix=0;
        for part in path.split('.') {
            let k=key(&json!({"str":{"pre":prefix,"str":part}}));
            prefix=*self.names.get(&k).unwrap_or_else(||panic!("missing {path} at {part}"));
        }
        prefix
    }
    fn stats(&self,label: &str) {
        eprintln!("{label}: {} names, {} levels, {} expressions, {} declaration records",
            self.names.len(),self.levels.len(),self.exprs.len(),self.decls.len());
    }
    fn prim(&mut self, k: &str, v: &Value) -> (u32,bool) {
        match k {
            "in" => symbol(&mut self.names,v,1),
            "il" => symbol(&mut self.levels,v,1),
            "ie" => {
                let ek=expr_key(v,&mut self.payloads);
                let next=num(self.exprs.len());
                let index=*self.exprs.entry(ek).or_insert(next);
                (index,index==next)
            }
            _ => unreachable!(),
        }
    }
    fn input(&mut self, mut v: Value, refs: Option<&mut References>, out: &mut impl Write) {
        let extension=refs.is_some();
        if let Some(r)=&refs { r.remap(&mut v); }
        for k in ["ie","in","il"] {
            if let Some(idx)=v.as_object_mut().unwrap().remove(k) {
                let old=id(&idx);
                let (new,fresh)=self.prim(k,&v);
                if let Some(r)=refs {
                    r.append(k,old,new);
                    if let Some(pi)=v.get("forallE") {
                        self.forall_bodies.insert(new,id(&pi["body"]));
                    }
                    if fresh {
                        v[k]=Value::from(new);
                        writeln!(out,"{v}").unwrap();
                    }
                } else {
                    assert!(fresh,"duplicate primitive in original stream");
                    assert_eq!(old,new,"reference mismatch in original stream");
                }
                return;
            }
        }
        let obj=v.as_object().unwrap();
        assert_eq!(obj.len(),1);
        let (tag,record)=obj.iter().next().unwrap();
        let name=if tag=="inductive" {id(&record["types"][0]["name"])}
            else {id(&record["name"])};
        if let Some(first)=self.decls.get(&name) {
            assert!(extension,"duplicate declaration in original stream");
            assert_eq!(first,&key(&v),"different shared declarations with index {name}");
            self.skipped+=1;
            return;
        }
        if extension {
            assert_ne!(tag,"axiom","new axiom in extension");
            if tag=="thm" && record["levelParams"]==json!([]) {
                self.clients.insert(name,id(&record["type"]));
            }
            writeln!(out,"{v}").unwrap();
        }
        self.decls.insert(name,key(&v));
    }
    fn node(&mut self, k: &str,mut v: Value,out:&mut impl Write) -> u32 {
        let (idx,fresh)=self.prim(k,&v);
        if fresh {
            v[k]=Value::from(idx);
            writeln!(out,"{v}").unwrap();
        }
        idx
    }
    // With a theorem P : A and a client C : A → B emit C P : B.
    // The body of the product is already B for a nondependent arrow.
    // The kernel checks this conclusion, including definitional equality
    // of the input types, the arities and absence of loose bound variables.
    fn apply(&mut self,clients:&str,proven:u32,out:&mut impl Write) {
        let p=self.node("ie",json!({"const":{"name":proven,"us":[]}}),out);
        for path in clients.lines() {
            let name=self.locate(path);
            let pi=self.clients.get(&name).expect("expected new closed-universe client");
            let ty=*self.forall_bodies.get(pi).expect("client needs an outer arrow");
            let f=self.node("ie",json!({"const":{"name":name,"us":[]}}),out);
            let proof=self.node("ie",json!({"app":{"fn":f,"arg":p}}),out);
            let result=self.node("in",json!({"str":{"pre":name,"str":"applied"}}),out);
            let thm=json!({"thm":{"name":result,"levelParams":[],"type":ty,
                "value":proof,"all":[result]}});
            assert!(self.decls.insert(result,key(&thm)).is_none());
            writeln!(out,"{thm}").unwrap();
            eprintln!("{path}.applied  type {ty}  proof {proof}");
        }
    }
}

fn main() {
    let path=std::env::args().nth(1).expect("missing clients.txt");
    let clients=fs::read_to_string(path).unwrap();
    assert!(!clients.trim().is_empty());
    let mut buf=Vec::new();
    let stdin=io::stdin();
    let mut input=stdin.lock();
    let mut out=BufWriter::new(io::stdout().lock());
    let mut table=Table::new();
    let mut refs=References::new();
    let mut header=Value::Null;
    let mut primary=None;
    while input.read_until(b'\n', &mut buf).unwrap()!=0 {
        let v:Value=serde_json::from_slice(&buf).unwrap();
        buf.clear();
        if let Some(m)=v.get("meta") {
            assert_eq!(m["format"]["version"],"3.1.0");
            if header.is_null() {
                header=v;
            } else {
                assert!(primary.is_none());
                assert_eq!(header,v,"metadata mismatch");
                table.stats("Original export");
                let id=table.locate(PROOF);
                let d:Value=serde_json::from_slice(table.decls.get(&id).unwrap()).unwrap();
                assert!(d.get("thm").is_some() && d["thm"]["levelParams"]==json!([]));
                primary=Some(id);
                eprintln!("Using theorem {PROOF} (name {id})");
            }
        } else {
            assert!(!header.is_null());
            table.input(v,primary.map(|_| &mut refs),&mut out);
        }
    }
    eprintln!("Identical shared declaration records: {}",table.skipped);
    table.stats("After client import");
    table.apply(&clients,primary.expect("missing second export"),&mut out);
    table.stats("Final export");
    out.flush().unwrap();
}
