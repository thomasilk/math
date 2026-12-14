"""Extended greedy orbit of 2 for comparison. Requires python-flint 0.9.0."""
from pathlib import Path
import json
import sys
import flint
from flint import arb, ctx
from digits import whole

OUT = Path(__file__).with_name("forward.json")
inputs = json.loads(OUT.with_name("digits.json").read_text())
N, T = 1300, 10**48


def make(precision):
    ctx.prec = precision
    k = int(inputs["seed"].replace(".",""))
    # Strictly certify both ends by substitution.
    rlo, rhi = arb(k)/T, arb(k+1)/T
    assert rlo.exp() < rlo+2 and rhi.exp() > rhi+2
    x = arb(2)
    tails, digits = [str(2*T)], []
    for _ in range(N):
        y = x.exp()-2
        d = whole(y-rlo)
        x = y-d
        assert x > rhi and x < rlo+1 and 0 <= d <= 5
        tails.append(str(whole(x*T)))
        digits.append(str(d))
    actual = inputs["records"]["2"]
    assert tails[:257] == [s.replace(".","") for s in actual["tails"]]
    assert digits[:256] == list(map(str,actual["digits"]))
    return dict(places=48, seed=str(k), digits="".join(digits), tails=tails)


def main():
    assert __debug__
    print("python-flint", flint.__version__)
    obj = make(4*N+200)
    assert obj == make(5*N+400)
    if "--write" in sys.argv:
        OUT.write_text(json.dumps(obj, indent=2)+"\n")
    assert obj == json.loads(OUT.read_text())
    print("All", N, "digits and scaled tails agreed at",4*N+200,"and",5*N+400,"bits.")
    print("The first 256 digits and 257 tails agree with digits.json.")


if __name__ == "__main__":
    main()

