"""Small library of certified constants for Depth.html. python-flint 0.9.0.
Run with --write to update pivots.json or with no options to recheck it.
No transcendence or algebraic independence claim depends on numerics.
"""
from pathlib import Path
import json
import sys
import flint
from flint import arb, ctx
from digits import whole

OUT = Path(__file__).with_name("pivots.json")
DATA = json.loads(OUT.with_name("digits.json").read_text())
WIDTH, DEPTH = 740, 12


def make(precision):
    ctx.prec = precision
    # Display the actual floor times 10^-WIDTH. Record a few extra
    # digits of A for independently checking the defining equations.
    def encode(t, places=WIDTH):
        return str(whole(t * 10**places))

    path = DATA["records"]["2"]
    x = arb(2)
    tails = [encode(x)]
    for k in path["digits"][:DEPTH]:
        x = x.exp() - 2 - k
        assert encode(x, 48) == path["tails"][len(tails)].replace(".", "")
        tails.append(encode(x))

    lam = (3 + arb(2).sqrt())/4
    poles, guards = [], []
    a = arb(4)/3
    for j in range(DEPTH+1):
        guards.append(encode(a,800-3*j))
        u = lam*a
        a = (a+2).log()
        row = {}
        for name, pivot in (("equal", u), ("adjacent", u-1+a),
                            ("separated", (u.exp()+1).log()), ("odd", 1+u.exp()/8)):
            assert 1 < pivot < 2
            row[name] = encode(pivot)
        poles.append(row)
    guards.append(encode(a,800-3*(DEPTH+1)))
    return dict(width=WIDTH, depth=DEPTH, tails=tails, pivots=poles, guards=guards,
                digits="".join(map(str,path["digits"])))


def main():
    assert __debug__
    print("python-flint", flint.__version__)
    q = make(3456)
    assert q == make(4608)
    print("Agreement of two interval calculations at 3456 and 4608 bits.")
    print(len(q["tails"]), "tail enclosures,", len(q["pivots"])*4, "pivots,",
          len(q["guards"]), "auxiliary log values.")
    if "--write" in sys.argv:
        OUT.write_text(json.dumps(q, indent=2) + "\n")
    assert q == json.loads(OUT.read_text())
    print("All enclosures in pivots.json checked.")


if __name__ == "__main__":
    main()

