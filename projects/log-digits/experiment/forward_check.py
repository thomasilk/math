"""Check the extended orbit using Python's integer arithmetic only."""
from pathlib import Path
import json
import integer_check as ar

assert __debug__
ar.BITS = 4800
D = ar.D = 1 << ar.BITS
data = json.loads(Path(__file__).with_name("forward.json").read_text())
assert len(data["digits"]) == 1300 and data["places"] == 48 and len(data["tails"]) == 1301
T = 10**data["places"]
r = int(data["seed"])
assert T < r < 4*T//3
q, z = ar.ceil_ratio(r*D,T),(r+1)*D//T
assert ar.exponential((q,q))[1] < q+2*D
assert ar.exponential((z,z))[0] > z+2*D
x = y = 2*D
assert int(data["tails"][0]) == 2*T
for h,(k,t) in enumerate(zip(data["digits"],data["tails"][1:])):
    x,y = ar.exponential((x,y))
    assert 0 <= int(k) <= 5
    sub = (int(k)+2)*D
    x,y = x-sub,y-sub
    assert (r+1)*D < x*T <= y*T < (r+T)*D
    assert x*T//D == y*T//D == int(t)
    if h%200 == 199:
        print("Verified",h+1,"digits.",flush=True)
print("The root interval, 1300 digits and 1301 tails all passed.")
print("Final interval width in units of 2^-4800 has bit length",(y-x).bit_length())

