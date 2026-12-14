"""Rigorous nested-logarithm examples. Requires python-flint 0.9.0.
Run with no arguments to verify digits.json or use --write to regenerate.
Only finite numerical enclosures are claimed here. The proofs of the
infinite statements are in the Lean package and the accompanying note.
"""
from pathlib import Path
import json
import sys
import flint
from flint import arb, ctx

N = 256
PLACES = 48
OUTPUT = Path(__file__).with_name("digits.json")


def root():
    # r in [1,4/3]. On this interval log(x+2) has derivative at most 1/3.
    y = arb(1)
    for _ in range(ctx.prec):
        y = (y + 2).log()
    # Initial error < 1. A looser bound 2^-prec suffices.
    r = y + arb(0, arb(2)**(-ctx.prec))
    assert 1 < r and r < arb(4)/3 and (r.exp()-r-2).contains(0)
    return r


def whole(x):
    k = x.floor().unique_fmpz()
    if k is None:
        raise ArithmeticError("Inconclusive floor. Increase the working precision.")
    return int(k)


def decimal(x):
    a = whole(x * 10**PLACES)
    q, d = divmod(a, 10**PLACES)
    return str(q) + "." + str(d).zfill(PLACES)


def sci(x):
    # A lower decimal truncation with 14 significant digits.
    assert 0 < x
    n = whole(x.log()/arb(10).log())
    m = str(whole(x * arb(10)**(13-n)))
    assert len(m) == 14
    return m[0] + "." + m[1:] + "e" + str(n)


def read(t, r, initial=None, exact_log4=False):
    assert r < t
    x = t
    digits, tails, cuts = [], [], []
    for i in range(N):
        tails.append(decimal(x))
        h = x.exp() - 2
        if exact_log4 and i == 0:
            # exp(log 4) = 4 exactly. Avoid a spurious uncertainty at a decimal boundary.
            assert h.contains(2)
            h = arb(2)
        k = whole(h-r)
        if i == 0 and initial is not None:
            k = initial
        else:
            assert r < h-k and h-k < r+1
        assert k >= 0 and x < 4
        if i >= (2 if initial is not None else 1):
            assert k <= 5
        digits.append(k)
        x = h-k
        assert r < x
        n = i+1
        y = r
        for d in reversed(digits):
            y = (y + d + 2).log()
        assert 0 < t-y
        # The alternate first choice need not satisfy the unit tail bound.
        if n > 1 or initial is None:
            assert (t-y)*(r+2)**n < 1
        cuts.append(dict(n=n, value=decimal(y), error=sci(t-y)))
    tails.append(decimal(x))
    return dict(digits=digits, tails=tails, cuts=cuts)


def make(precision):
    ctx.prec = precision
    r = root()
    records = {k: read(x, r, exact_log4=(k == "log4")) for k, x in {
        "2": arb(2),
        "sqrt2": arb(2).sqrt(),
        "phi": (arb(1)+arb(5).sqrt())/2,
        "3/2": arb(3)/2,
        "log4": arb(4).log(),
        "e": arb(1).exp(),
        "pi": arb.pi(),
    }.items()}
    records["2alt"] = read(arb(2), r, 3)
    return dict(length=N, decimal_places=PLACES, seed=decimal(r), records=records)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    a = make(4*N+256)
    b = make(6*N+384)
    assert a == b
    if sys.argv[1:] == ["--write"]:
        OUTPUT.write_text(json.dumps(a, ensure_ascii=False, separators=(",",":"))+"\n")
    else:
        assert not sys.argv[1:]
        assert json.loads(OUTPUT.read_text()) == a
    print("python-flint", flint.__version__, "at", 4*N+256, "and", 6*N+384, "bits")
    print("Root prefix", a["seed"])
    for k, record in a["records"].items():
        print(k, record["digits"][:24])
    print("Two precision checks matched for all", N*len(a["records"]), "digits.")
    print("All", N*len(a["records"]), "backward cuts and errors matched too.")
    print("Every displayed decimal is truncated down, with the last place certified.")


if __name__ == "__main__":
    main()

