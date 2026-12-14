"""Compare the three streams without using the Rust joiner's reindexing.

Run after "bash check.sh rebuild". See README. This checks structure and
content, not typing. It is complementary to the independent kernel check.
Only the pinned NDJSON 3.1.0 inputs are in scope. Python 3.11+ and zstd.
"""
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE
import json
import os
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

BASE = Path(os.environ.get("BASE", "work/discrepancy.ndjson.zst"))
CLIENTS = Path(os.environ.get("CLIENTS", "work/clients.ndjson.zst"))
SUFFIX = Path(os.environ.get("SUFFIX", "applications.ndjson.zst"))
PROOF = "OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq"
TARGETS = Path("clients.txt").read_text().splitlines()
assert len(set(TARGETS)) == len(TARGETS) == 19

def H(tag, *pieces):
    # Each field before the last is a fixed 32-byte digest. Only the
    # final field can have variable length. Tags are distinct and delimited.
    return sha256(tag.encode() + b"\0" + b"".join(pieces)).digest()

def named(s):
    h = H("anonymous")
    for component in s.split("."):
        h = H("str", h, component.encode())
    return h

def const(s):
    return H("const", named(s))

QUERIES = {named(x) for x in [PROOF, *TARGETS, *(t+".applied" for t in TARGETS)]}

def transform(fields, names, expr):
    # Canonicalize each declaration with all references replaced by
    # the contents of the referenced nodes. Preserve every other field.
    out = {}
    for k, v in fields.items():
        if k in ("name", "induct", "ctor"):
            out[k] = names[v].hex()
        elif k in ("levelParams", "all", "ctors"):
            out[k] = [names[a].hex() for a in v]
        elif k in ("type", "value", "rhs"):
            out[k] = expr(v).hex()
        elif k == "rules":
            out[k] = [transform(t, names, expr) for t in v]
        else:
            assert k in {"hints", "safety", "numParams", "numMotives", "numMinors",
                         "isUnsafe", "numIndices", "isReflexive", "numNested", "k",
                         "isRec", "cidx", "numFields", "kind", "nfields"}, k
            out[k] = v
    return out

class Reader:
    def __init__(self, remember_bodies):
        self.names = [H("anonymous")]
        self.levels = [H("zero")]
        self.terms = bytearray()
        self.bodies = {} if remember_bodies else None
        self.declarations = {}
        self.queried = {}
        self.meta = None

    def expr(self, idx):
        pos = idx * 32
        result = self.terms[pos:pos+32]
        assert idx >= 0 and len(result) == 32
        return bytes(result)

    def read(self, path):
        h = sha256()
        with Popen(["zstd", "-dcq", "--", str(path)], stdout=PIPE) as p:
            for line in p.stdout:
                h.update(line)
                self.add(json.loads(line.decode()))
            assert p.wait() == 0
        print(path.name, "uncompressed SHA-256", h.hexdigest(), flush=True)
        print(len(self.terms)//32, "expressions and", len(self.declarations),
              "declaration records so far", flush=True)
        return h.hexdigest()

    def add(self, v):
        if "ie" in v:
            assert v.pop("ie") * 32 == len(self.terms) and len(v) == 1
            ((kind, x),) = v.items()
            e = self.expr
            if kind == "app":
                h = H(kind, e(x["fn"]), e(x["arg"]))
            elif kind == "const":
                h = H(kind, self.names[x["name"]], *(self.levels[j] for j in x["us"]))
            elif kind in ("forallE", "lam"):
                # Bound occurrences use de Bruijn indices. Binder labels
                # and pretty-printing hints have no role here.
                h = H(kind, e(x["type"]), e(x["body"]))
                if kind == "forallE" and self.bodies is not None:
                    self.bodies[h] = e(x["body"])
            elif kind == "letE":
                h = H(kind, e(x["type"]), e(x["value"]), e(x["body"]))
            elif kind == "sort":
                h = H(kind, self.levels[x])
            elif kind == "proj":
                h = H(kind, self.names[x["typeName"]], e(x["struct"]), str(x["idx"]).encode())
            else:
                assert kind in ("bvar", "natVal", "strVal")
                h = H(kind, str(x).encode())
            self.terms.extend(h)
        elif "in" in v:
            assert v.pop("in") == len(self.names)
            ((kind, x),) = v.items()
            assert kind in ("str", "num")
            s = x["str"] if kind == "str" else str(x["i"])
            self.names.append(H(kind, self.names[x["pre"]], s.encode()))
        elif "il" in v:
            assert v.pop("il") == len(self.levels)
            ((kind, x),) = v.items()
            if kind == "param":
                h = H(kind, self.names[x])
            elif kind == "succ":
                h = H(kind, self.levels[x])
            else:
                assert kind in ("max", "imax") and len(x) == 2
                h = H(kind, self.levels[x[0]], self.levels[x[1]])
            self.levels.append(h)
        elif "meta" in v:
            assert self.meta is None
            self.meta = v["meta"]
            assert self.meta["format"]["version"] == "3.1.0"
        else:
            ((kind, x),) = v.items()
            if kind == "inductive":
                assert set(x) == {"types", "ctors", "recs"}
                name = self.names[x["types"][0]["name"]]
                body = {k:[transform(d, self.names, self.expr) for d in a] for k,a in x.items()}
            else:
                assert kind in ("def", "opaque", "thm", "axiom", "quot")
                name = self.names[x["name"]]
                body = transform(x, self.names, self.expr)
            assert name not in self.declarations
            self.declarations[name] = H(kind, json.dumps(body, sort_keys=True).encode())
            if name in QUERIES:
                assert kind == "thm" and x["levelParams"] == []
                self.queried[name] = self.expr(x["type"]), self.expr(x["value"])

def main():
    client = Reader(True)
    assert client.read(CLIENTS) == "e7410ac64743a44bb1b9d91313f873a269587979b9bf80bb3e70261e803c9e49"
    assert set(client.queried) == {named(t) for t in TARGETS}
    conclusions = {t:client.bodies[client.queried[named(t)][0]] for t in TARGETS}
    declarations = client.declarations
    metadata = client.meta
    del client
    combined = Reader(False)
    assert combined.read(BASE) == "20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54"
    assert combined.meta == metadata
    assert set(combined.queried) == {named(PROOF)}
    original = set(combined.declarations)
    suffix_hash = combined.read(SUFFIX)
    assert set(combined.queried) == QUERIES
    for n, d in declarations.items():
        assert combined.declarations[n] == d, n.hex()
    common = len(original.intersection(declarations))
    assert common == 33365
    print("All", len(declarations), "client records matched, including", common, "shared records.")
    applied = {named(t + ".applied") for t in TARGETS}
    assert set(combined.declarations) == original.union(declarations, applied)
    for t in TARGETS:
        ty, val = combined.queried[named(t+".applied")]
        assert val == H("app", const(t), const(PROOF)), t
        assert ty == conclusions[t], t
        print(t + ".applied", "conclusion", ty.hex())
    assert suffix_hash == "6ce6eab4c1927e03ad95fb2159ccee1311535e5468f5188895f2b94e2010c2b3"
    print("All 19 proof applications and conclusion types matched. No extra records.")

if __name__ == "__main__":
    main()

