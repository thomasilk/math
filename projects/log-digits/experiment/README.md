# Two offline experiments

Open [Read.html](Read.html) for the nested readings and approximations or [Depth.html](Depth.html) for the matching-digit construction. Both are self-contained, including the JavaScript, input bounds, fonts and font licenses. Use a modern browser with BigInt enabled. The buttons do not send data over the network.

## Reading a number

Select 2 and read the first few digits. The second greedy digit is zero. Replacing the remainder by the constant zero tail therefore gives exactly the same approximation after one digit as after two. Switch to the alternate reading of 2 to compare the first three tails. The second tails in the two readings are related over the field containing e as explained on page 56. The first 256 digits, tails and truncation errors in all eight records have two separate checks.

## Finding the first disagreement

The starting controls in [Depth.html](Depth.html) request at least 128 matching logarithm digits and v within 10^−18 of 2. There are actually 405 matches. For 844 matches try depth 12, depth at step 12 equal to zero, a requested prefix of 256 and exponent 64. Use the exact number panel to inspect the full expression. The last two input controls set lower bounds on the closeness and the requested length. Extra matches are expected.

The controls describe 247 half-step paths, including alternatives with identical counts in whole rounds. Combining these with every prefix and accuracy setting gives 4,062,656 combinations. The integer scale coalesces some examples into 140,532 distinct pairs of path and scale. Separate calculations checked all of these, including the two first differing digits.

## Reproduction

Use Python 3.11 or later with assertions enabled and Node.js with BigInt. Python-flint 0.9.0 is required for the Arb scripts. The integer scripts need only the standard library. Run in this directory. The programs read the included tables and compare all entries.

~~~bash
python3 digits.py
python3 integer_check.py
python3 pivots.py
python3 pivot_check.py
python3 forward.py
python3 forward_check.py
python3 difference_check.py
node test_depth.cjs
~~~

- [digits.py](digits.py) and [integer_check.py](integer_check.py) check [digits.json](digits.json) at 2,048 digit positions. The second program uses integer bounds from Taylor series and independent formulas for constants and logarithmic errors.
- [pivots.py](pivots.py) and [pivot_check.py](pivot_check.py) check [pivots.json](pivots.json). Every logarithm in the independent check is verified by comparing exponentials at rational endpoints. A rational multiple of a pivot puts the prescribed turn at a known distance from the orbit of 2.
- [forward.py](forward.py) and [forward_check.py](forward_check.py) verify all 1,300 digits and 1,301 tail enclosures in [forward.json](forward.json).
- [difference_check.py](difference_check.py) uses Arb expm1 at every step. [test_depth.cjs](test_depth.cjs) uses the same [integer engine](depth_engine.js) as the web page and checks every distinct setting. Both produce a SHA-256 digest of the same ordered comparison rows. The Node test compares with [the saved Arb run](../checks/differences-arb.log). A fresh digest can also be supplied as the first argument. Rows are in increasing order of depth d, depth b at step d, default then alternative half-step path, and decimal scale exponent s. Each row lists d, b, the variant, p, s, the common prefix length, the original next digit and the new next digit, comma-separated with LF line endings.
- [Browser checks for Read](../checks/digits-browser.log) and [Depth](../checks/depth-browser.log) include small screens and keyboard controls. Arithmetic checks are independent of rendering.

For the underlying inequalities and their hypotheses, see pages 37–40 of [the note](../Reading-a-number-in-logarithms.pdf). The digit matches and positive error intervals follow from arithmetic. The claims about minimal algebraic depth and independence rely on D. A numerical match cannot supply that theorem.

