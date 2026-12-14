"""Change only the type of the last of 19 new theorem records.

This is a rejection test for the independent checker. No changes are
made to the original export, the extension, the Lean sources or axioms.
"""
import json
import sys
from collections import deque

# The only records needed are the 19 applications at the end of the
# pinned extension. Keep a short rolling buffer.
end = deque()
for line in sys.stdin.buffer:
    if len(end) == 180:
        sys.stdout.buffer.write(end.popleft())
    end.append(line)
last = json.loads(end.pop())
first = next(json.loads(x)["thm"] for x in end
             if b'"thm":' in x and json.loads(x)["thm"]["name"] == 1166919)
assert last["thm"]["name"] == 1166937
assert last["thm"]["type"] == 36398540
assert first["type"] != last["thm"]["type"]
print("Last conclusion changed from", last["thm"]["type"], "to", first["type"],
      "with proof", last["thm"]["value"], "retained.", file=sys.stderr)
last["thm"]["type"] = first["type"]
for line in end:
    sys.stdout.buffer.write(line)
sys.stdout.buffer.write(json.dumps(last, separators=(",", ":")).encode() + b"\n")

