"""Finite checks for 'What a translate can reach'. Python 3.11+.

These arithmetic examples illustrate the theorem. The Lean proof is separate.
check_stars uses product groups. check_cyclic uses a single cycle as in the
sharpness construction, with arbitrary subsets in the two blocks.
"""
from fractions import Fraction as Q
from itertools import combinations
from decimal import Decimal, getcontext
from math import ceil, comb


def check_stars():
    actions = spans = families = cases = sharp = 0
    for M in range(2, 12):
        for k in range(1, M + 1):
            H = comb(M, k)
            stars = [sum(1 << j for j, subset in enumerate(combinations(range(M), k))
                         if i in subset) for i in range(M)]
            h = comb(M-1, k-1)
            assert all(x.bit_count() == h for x in stars)
            hits = []
            for t in range(M+1):
                for I in combinations(range(M), t):
                    u = 0
                    for i in I:
                        u |= stars[i]
                    assert u.bit_count() == H - comb(M-t, k)
                    spans += 1
                hits.append(u.bit_count())
            for B in range(1, 10):
                for l in range(B):
                    if l*M >= B*k:
                        continue
                    inactive = [sum(1 << (H+(i+j) % B) for j in range(l))
                                for i in range(B)]
                    origin = stars[0] | inactive[0]
                    all_actions = [((a | b) & origin).bit_count() for a in stars for b in inactive]
                    moment = Q(sum(all_actions), M*B)
                    assert moment == Q(h*h, H) + Q(l*l, B)
                    actions += len(all_actions)
                    families += 1
                    for z in [0, 1, 3]:
                        D, n = H+B, h+l+z
                        a, c, r, p = Q(h+l, n), Q(h, n), Q(H, D), Q(n, D)
                        m = moment * D / n**2
                        assert m > a*a and r*a < c
                        assert r*(1-r)*(m-a**2) == (c-r*a)**2
                        assert c*p/r == Q(k, M)
                        assert r >= c*c/m and (r == c*c/m) == (l == 0)
                        sharp += int(r > c*c/m)
                        for t, hit in enumerate(hits):
                            cover = r*(1 - (1-c*p/r)**t)
                            assert Q(hit, D) >= cover
                            assert (Q(hit, D) == cover) == (t <= 1 or k == M)
                            cases += 1
    print(f"{families} actions on two blocks. {actions} overlaps. {spans} unions.")
    print(f"{cases} exact finite comparisons. {sharp} strict improvements of the effective rank.")


def check_cyclic():
    """Enumerate both blocks, even when the cycle shifts them together."""
    models = agreements = 0
    for M in range(2, 12):
        # A star consists of all subset labels containing the given button.
        # Distinguish copies of the two blocks even at equal subset sizes.
        stars = {}
        for k in range(M+1):
            labels = list(combinations(range(M), k))
            stars[k] = tuple(sum(1 << j for j, t in enumerate(labels) if i in t)
                             for i in range(M))
        for k in range(1, M+1):
            for l in range(k+1):
                H, B = comb(M, k), comb(M, l)
                full = tuple(a | b << H for a, b in zip(stars[k], stars[l]))
                seen = full[0].bit_count()
                h = stars[k][0].bit_count()
                assert seen == h + stars[l][0].bit_count()
                D = H + B
                q, y, sigma = Q(k, M), Q(l, M), Q(H, D)
                overlap = Q(sum((full[0] & v).bit_count() for v in full), M)
                assert overlap == H*q*q + B*y*y
                p = Q(seen, D)
                if k == l:
                    assert overlap/D == p**2
                else:
                    assert overlap/D > p**2
                # No unused inputs, so a = 1.
                c, m = Q(h, seen), overlap * D / seen**2
                assert sigma <= c
                assert sigma*(1-sigma)*(m-1) == (c-sigma)**2
                assert q == c*p/sigma
                models += 1
                for t in range(M+1):
                    moved = 0
                    for mask in stars[k][:t]:
                        moved |= mask
                    assert moved.bit_count() == H-comb(M-t, k)
                    assert Q(moved.bit_count(), D) >= sigma*(1-(1-q)**t)
                    agreements += 1
    print(f"{models} two-block cyclic models. {agreements} coverage comparisons.")


def budget(h):
    """For rational 1 <= h < 2, return first minimum t and exact coverage / r."""
    if not isinstance(h, Q) or not Q(1) <= h < Q(2):
        raise ValueError("Pass h as a Fraction in [1, 2).")
    left, right = 1, max(1, ceil(h/(2-h)-1))

    def entry(t):
        return 1-(1-h/(t+1))**t

    while left < right:
        middle = (left+right)//2
        if entry(middle) <= entry(middle+1):
            right = middle
        else:
            left = middle+1
    assert left == 1 or entry(left) < entry(left-1)
    assert entry(left) <= entry(left+1)
    return left, entry(left)


def check_budgets():
    comparisons = 0
    for numerator in range(1000, 2000):
        h = Q(numerator, 1000)
        t, answer = budget(h)
        # Compare with exhaustive enumeration, including terms past N.
        N = max(1, ceil(h/(2-h)-1))
        values = [1-(1-h/(i+1))**i for i in range(1, N+7)]
        assert t == values.index(min(values))+1 and answer == min(values)
        assert all((u <= v) == (t <= i)
                   for i, (u, v) in enumerate(zip(values, values[1:]), 1))
        assert (answer == h/2) == (h <= Q(3, 2))
        comparisons += len(values)
    assert budget(Q(9, 5)) == (5, Q(83193, 100000))
    print(f"1,000 rational budgets. {comparisons:,} exact entries checked.")
    for h in (Q(1), Q(3, 2), Q(8, 5), Q(9, 5), Q(19, 10), Q(199, 100)):
        t, ans = budget(h)
        print(f"h={str(h):7s} t={t:3} normalized minimum={float(ans):.9f}")


def extras():
    # An example in which the full and allowed sets have different sizes.
    H, B, k, M, l, z = 10, 5, 2, 5, 1, 1
    h = comb(M-1, k-1)
    D, n = H+B, h+l+z
    a, c, r, p = Q(h+l, n), Q(h, n), Q(H, D), Q(n, D)
    m = (Q(h*h, H)+Q(l*l, B))*D/n**2
    print(f"D={D} n={n} a={a} c={c} m={m} p={p} r={r} old={c*c/m}")
    for t in range(1, M+1):
        print(f"t={t} lower={D*r*(1-(1-c*p/r)**t)} exact={H-comb(M-t, k)}")
    print("b   common bound   exact loss  twice the budget   b^4 times double loss")
    getcontext().prec = 50
    for b in map(Decimal, (2, 3, 5, 10, 20, 50, 100, 1000, 10000)):
        a, c, m = 1-5/b**4, 1-5/b**4-b**-8, 1+9/b**4
        w = m+c**2-(a-c)**2
        r = 2*c**2/(w+((m-a*a)*(m-(a-2*c)**2)).sqrt())
        L = (1+2*b*b).ln()
        assert a*L >= 1 and c*L/r >= 2
        miss = lambda t: 1-r+r*(-t*c/r).exp()
        old = f"{7/(8*b*b):.6g}" if b*b >= 72 else "n/a"
        assert miss(2*L) <= 77/(4*b**4)
        print(f"{b:3} {old:>12s} {miss(L):12.6g} {miss(2*L):16.6g} {b**4*miss(2*L):12.5f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the example checks are active.")
    check_stars()
    check_cyclic()
    check_budgets()
    extras()
