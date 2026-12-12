"""Recompute the small tables for residue counts, pairs of squares and endpoints.

This standalone cross-check needs only Python's standard library and no Lean
artifacts. The separate fourth_audit.py reads the common-pair certificates.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb


@lru_cache(None)
def fits(x, y, d, s):
    """Perimeter test with the leading-coefficient condition at equality."""
    if x + y != d + s + 2:
        return x + y < d + s + 2
    return sum((-1)**i * comb(d, i) * comb(s, x-1-i)
               for i in range(min(x, d+1)) if x-1-i <= s) == 0


def box(x, y, t, r, d, s):
    return (fits(x, y, d, s) and fits(t, r, d, s)
            and fits(t, y, 19-d, 19-s) and fits(x, r, 19-d, 19-s))


def residues():
    """Count ordered completions of each possible first residue rectangle."""
    table = {}
    for x, y in product(range(10, 19), repeat=2):
        for d, s in product(range(20), repeat=2):
            if (d+s) % 2 or abs(d-s) > 3 or not box(x, y, 19-x, 19-y, d, s):
                continue
            counts = []
            for M, N in [(18, 18), (19, 18), (18, 19)]:
                count = 0
                for k, l in product(range(1, M), range(1, N)):
                    if not box(k, l, M-k, N-l, d, 19-s):
                        continue
                    for u, v in product(range(20), repeat=2):
                        if (box(x, l, 19-x, N-l, u, v)
                                and box(k, y, M-k, 19-y, 19-u, v)):
                            count += 1
                            if d != s:
                                assert 8 <= k <= 10 and 9 <= u <= 10 and 9 <= v <= 10
                                assert l == (18-k if d == 9 else k)
                counts.append(count)
            table[x, y, d, s] = counts
    assert table == {
        (10, 10, 9, 9): [36, 24, 24], (10, 10, 10, 10): [36, 24, 24],
        (10, 10, 9, 11): [12, 0, 0], (10, 10, 11, 9): [12, 0, 0],
        (11, 11, 9, 11): [0, 0, 0], (11, 11, 11, 9): [0, 0, 0],
    }
    print("Residue table")
    for key in sorted(table):
        print(key, table[key])


def squares():
    for r in [2, 4]:
        for w in combinations(range(r, 75, 4), 5):
            a = w[-1]
            if a + w[-2] > 74:
                continue
            for k in product(*[(a-b, a+b) for b in w[:-1]]):
                if all(y-x in k or x+y in k for x, y in combinations(w[:-1], 2)):
                    yield w, tuple(sorted(k))


def signed(w):
    return tuple(sorted(w + tuple(-x for x in w)))


def matching(*rectangles):
    """Find disjoint pairs of difference and sum labels by augmenting paths."""
    neighbors = {}
    for a, b in rectangles:
        for x, y in product(a, b):
            neighbors.setdefault(y-x, set()).add(y+x)
    owner = {}

    def visit(d, seen):
        for s in neighbors[d]:
            if s in seen:
                continue
            seen.add(s)
            if s not in owner or visit(owner[s], seen):
                owner[s] = d
                return True
        return False

    for d in neighbors:
        visit(d, set())
    assert len(set(owner.values())) == len(owner)
    assert all(s in neighbors[d] for s, d in owner.items())
    return len(owner)


def mixed(W, V):
    if matching((W, V)) <= 20:
        return True
    for m, n in product(V, repeat=2):
        first = W, tuple(y for y in V if y != n)
        second = tuple(x for x in V if x != m), W
        if matching(first, second) <= 20:
            return True
    return False


def degree_counts(w, v, scale):
    W, V = signed(w), signed(v)
    for k, size in zip([2, 6, 10, 14], [18, 14, 10, 6]):
        b = k * scale
        sums = {x+y for x, y in product(W, V) if abs(y-x) == b
                and (abs(y+x) > b if scale == 1 else (y+x) % 3 != 0)}
        assert len(sums) == size
        if k == 14:
            for y in V:
                assert sum(abs(y-x) == b and x+y in sums for x in W) <= 1


def pairs():
    singles = list(squares())
    assert len(set(singles)) == len(singles) == 65
    central = []
    for w, k in singles:
        if w[0] % 4 != 2 or w[-1] > 37 or k[-1] > 37:
            continue
        W, J = signed(w), (0,) + signed(k)
        if all(y-x in J or y+x in J for x, y in product(J, repeat=2)):
            central.append((w, k, matching((W, J))))
    assert len(central) == 10
    assert {(w, k) for w, k, size in central if size <= 20} == {
        (tuple(range(b, b+17, 4)), (4, 8, 12, 16)) for b in (2, 6)
    }
    joint = [(w, v, k) for w, k in singles for v, l in singles
             if w[-1] <= 37 and k == l and w[0] % 4 != v[0] % 4 and w[-1]+v[-1] <= 74]
    assert len(joint) == 86
    rows = [(w, v, k) for w, v, k in joint if mixed(signed(w), signed(v))]
    assert Counter(k for _, _, k in rows) == {(4, 8, 12, 16): 19, (12, 24, 36, 48): 8}
    endpoints = Counter()
    for w, v, k in rows:
        if k[0] == 12:
            degree_counts(w, v, 3)
        else:
            A = max(w + v)
            endpoints[A] += 1
            assert sorted(w + v) == list(range(A-18, A+1, 2))
            if A == 38:
                assert w[-1] == 36
            if 22 <= A <= 36:
                degree_counts(w, v, 1)
    assert endpoints == {A: (1 if A == 38 else 2) for A in range(20, 39, 2)}
    print("Squares", len(singles), "central candidates", len(central),
          "joint triples", len(joint), "after matching", len(rows))
    print("Endpoint counts", dict(sorted(endpoints.items())))


def chart(A):
    """The value zero denotes a deletion away from all four endpoints."""
    B, L = A-18, 2*A-18
    ends = [A, -A, B, -B]
    lines = [18, -18, L, -L]
    supports = [set(c) for i in range(3) for c in combinations(lines, i)]
    edges = [(x, y, y-x, y+x) for x, y in product(ends, repeat=2) if abs(x) != abs(y)]
    counts = Counter()
    for m, n in product([0] + ends, repeat=2):
        for d, s in product(supports, repeat=2):
            if not all(m == x or n == y or a in d or b in s for x, y, a, b in edges):
                continue
            if len(d) == 2 and (d == s or d == {-k for k in s}):
                counts["common"] += 1
                continue
            assert m and abs(m) == abs(n)
            D, S = (d, s) if m == n else (s, d)
            if n < 0:
                D, S = {-k for k in D}, {-k for k in S}
            u, v = (-18 if abs(n) == A else 18), -L
            if {u, v} <= S:
                counts["A"] += 1
            elif {18, -18} <= D and u in S:
                counts["B"] += 1
            elif {L, -L} <= D and v in S:
                counts["C"] += 1
            else:
                raise AssertionError((m, n, d, s))
    assert counts == {"common": 90, "A": 72, "B": 16, "C": 16}
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertion checks")
    residues()
    pairs()
    for radius in range(24, 37, 2):
        result = chart(radius)
    print("Endpoint table for each even radius 24 through 36", dict(result))
