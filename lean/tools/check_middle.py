#!/usr/bin/env python3
"""Independent arithmetic checks for the common square and two excess occurrences.

Run with Python 3.10+ and SymPy (tested with 1.14.0). Accepts an optional
path to the directory containing the Queen75 Lean modules. No Lean or solver
is called. Only the two literal tables and the DoubleData witnesses are read.
"""

from ast import literal_eval
from collections import defaultdict
from itertools import combinations_with_replacement, product
from math import comb, gcd, isqrt, lcm
from pathlib import Path
import re
import sys

import sympy as sp


def module_path():
    if len(sys.argv) == 2:
        return Path(sys.argv[1])
    for base in (Path.cwd(), *Path(__file__).resolve().parents):
        for location in ("Queen75", "proof/Queen75", "release_build/proof/Queen75"):
            path = base / location
            if (path / "RadiiTable.lean").is_file():
                return path
    raise SystemExit("Pass the directory containing RadiiTable.lean as the argument.")


def read_table(path):
    source = path.read_text(encoding="utf-8")
    return literal_eval(source.split(":=", 1)[1].strip().split("\n\n")[0])


def signed(values):
    return list(values) + [-v for v in values]


def digit(value, index):
    return (value >> (32 * index)) % (2**32)


def check_double(path):
    """Decode the integer weights, verify every inequality and recompute coverage."""
    table = read_table(path / "RadiiTable.lean")
    assert len(table) == 88
    source = "\n".join(f.read_text(encoding="utf-8") for f in path.glob("DoubleData*.lean"))
    records = re.findall(r"def witness(\d+)_(\d+) : Cert := ⟨(.*?)⟩", source, re.DOTALL)
    witnesses = defaultdict(list)
    gains = []
    for index, number, text in records:
        P, Q = table[int(index)]
        Q0 = [0] + Q
        L, N, F, Af, Au, Av, c, h, k, weights = literal_eval("(" + text + ")")
        witnesses[int(index)].append((L, N))
        assert F >= 0 and F <= min(h, k)
        assert all(z in P and b >= 0 and w >= 0 for b, z, w in weights)
        f = [min(F, digit(Af, x)) for x in range(56)]
        u = [digit(Au, x) - 10**9 for x in range(111)]
        v = [digit(Av, x) - c for x in range(111)]
        for t in range(111):
            B = sum(w for b, z, w in weights if t in (b + z, abs(b - z)))
            assert v[t] >= B - c
        for x, y in combinations_with_replacement(range(56), 2):
            if x in P or y in P:
                continue
            if x % 2 != y % 2:
                assert v[y - x] + v[y + x] <= f[x] + f[y]
            if y - x in Q0 and y + x in Q0:
                assert u[y - x] + u[y + x] <= f[x] + f[y]

        def deficit(t, threshold):
            total = sum(w for b, z, w in weights if t == b)
            return max(0, threshold - f[t] - total)

        gain = (2 * sum(u[abs(t)] for t in [0] + signed(Q))
                + 4 * sum(f[t] for t in P) + 17 * (h + k)
                - sum(deficit(abs(t), h) for t in L)
                - sum(deficit(abs(t), k) for t in N)
                - 2 * sum(f[abs(t)] for t in range(-55, 56)) - 38 * c)
        assert gain > 0, (index, number)
        gains.append(gain)
    cases = []
    for index, (P, Q) in enumerate(table):
        Q0 = [0] + Q
        for M in range(16, 56):
            if any(z % 2 == M % 2 or z + M > 74 for z in P):
                continue
            C = {abs(M - a) for a in Q0 if abs(M - a) <= M}
            B = {t for t in range(M + 1) if t % 2 == M % 2 and
                 sum(t + r in Q0 or abs(t - r) in Q0 for r in C) >= 9}
            if min(len(C), len(B)) < 9 or sum(M - t <= 74 for t in signed(B)) < 17:
                continue
            assert any(set(signed(B)) <= set(L) and set(signed(C)) <= set(N)
                       for L, N in witnesses[index])
            cases.append(index)
    result = len(set(cases)), len(cases), len(gains), min(gains)
    assert result == (80, 712, 221, 236416)
    print("Double    pairs, triples, witnesses, minimum surplus", result)


def coeff(a, b, i):
    """Coefficient of z^i in (1-z)^a (1+z)^b."""
    return sum((-1)**j * comb(a, j) * comb(b, i - j) for j in range(min(i, a) + 1))


def check_equal(path):
    """Small leading-coefficient, invariant and deficit calculations."""
    for x, y, j in product(range(6, 14), range(6, 14), range(5)):
        if x + y == 17 + j and x != y:
            assert coeff(15, j, x - 1) and coeff(j, 15, x - 1)
    table = read_table(path / "FourthPairTable.lean")
    assert len(table) == 86
    weights = {4300, 5460, 6780, 8260, 9900, 11700, 13660, 15780}
    kept = []
    for W, V, K in table:
        if 2 * sum(x*x + x for x in W + V) in weights:
            assert K == [4, 8, 12, 16]
            kept.append(tuple(sorted(W + V)))
    expected = [tuple(range(2*n, 2*n + 19, 2)) for n in range(2, 10)] * 2
    assert sorted(kept) == sorted(expected)
    deficits = [sum(196 - min(196, j*j, (j-t)**2) for j in range(-16, 17))
                for t in range(-3, 4)]
    assert max(deficits) == 4240 and deficits[3] == 3654
    print("Eq19      triples, retained triples, maximum and single-centre deficits",
          (len(table), len(kept), max(deficits), deficits[3]))


def check_scalars():
    """Retain both adjacent integers for the column offset."""
    attempts = within_bounds = squares = 0
    for d, C, t, sign, shift in product(range(1, 5), range(-37, 38), range(-4, 5),
                                        (-1, 1), (0, 1)):
        A = 19*d + sign*C
        V = C - 75*t
        U = A - C - V
        a = (-(A + U)) // 77 + shift
        s = 77*a + A + U
        E = 37*A*A + 39*C*C - 342*d*d + U*U + V*V
        delta = 2*(E - 70300 - 75*(a*a + t*t)) - (s - 2*a)**2
        attempts += 1
        if abs(s) <= 74 and 0 <= delta <= (74 - abs(s))**2:
            within_bounds += 1
            squares += isqrt(delta)**2 == delta
    assert (attempts, within_bounds, squares) == (10800, 18, 0)
    print("Rect39    scalar trials, in bounds, squares", (attempts, within_bounds, squares))


def interpolation(columns, rows, minus, plus, n, degree, index):
    """Power-sum expansion using Newton's recurrence."""
    def expand(powers, sign):
        sequence = [sp.Integer(1)]
        for a in range(1, degree + 1):
            term = sum(sign * powers[b-1] * sequence[a-b] for b in range(1, a + 1))
            sequence.append(sp.expand(term / a))
        return sequence

    xs, ys = expand(columns, 1), expand(rows, 1)
    ds, ss = expand(minus, -1), expand(plus, -1)
    return sp.expand(sum(
        ds[a]*ss[b]*xs[c]*ys[degree-a-b-c]*coeff(n-a, n-b, index+c)
        for a in range(degree + 1)
        for b in range(degree - a + 1)
        for c in range(degree - a - b + 1)))


def rank(rows):
    """Fraction-free sparse elimination with row-content reduction."""
    pivots = {}
    for source in rows:
        denominator = lcm(*(int(v.q) for v in source.values()))
        row = {k: int(v * denominator) for k, v in source.items() if v}
        while row:
            column = max(row)
            if column not in pivots:
                pivots[column] = row
                break
            pivot = pivots[column]
            a, b = pivot[column], row[column]
            row = {k: a * row.get(k, 0) - b * pivot.get(k, 0) for k in row.keys() | pivot.keys()}
            divisor = gcd(*row.values())
            row = {k: v // divisor for k, v in row.items() if v}
    return len(pivots)


def check_algebra():
    """Build all Rect39 rows from the interpolation formula, independently of Lean."""
    A, B, S, D, U, V, C = sp.symbols("A B S D U V C")
    X, T, Y, R, H, J, K = second = sp.symbols("X T Y R H J K")
    t, y, r, h, j, k = third = sp.symbols("t y r h j k")
    x4, t4, y4, r4, h4, j4, k4 = fourth = sp.symbols("x4 t4 y4 r4 h4 j4 k4")
    columns, minor_columns = [0, X, 0, x4], [A, T, t, t4]
    rows, minor_rows = [S, Y, y, y4], [B, R, r, r4]
    first = [D, H, h, h4]
    minus, plus = [V-U, J, j, j4], [V+U, K, k, k4]

    def add(a, b):
        return [x + y for x, y in zip(a, b)]

    grids = {
        "XY": (columns, rows, first, first, 19, 19),
        "XR": (columns, minor_rows, minus, plus, 19, 19),
        "TY": (minor_columns, rows, minus, plus, 19, 18),
        "TR": (minor_columns, minor_rows, first, first, 19, 18),
        "FL": (add(columns, minor_columns), add(rows, minor_rows),
               add(first, minus), add(first, plus), 38, 38),
    }
    q = "XY21 XR20 TY20 FL20".split()
    c = "XR30 XR31 TY31 FL31 TR30 TY30 XY31".split()
    main = q + c + "XR42 TR41 TY41".split()
    final = "XY31 TR30 XR30 XR31 TY31 FL30 XY41 XY43 TR40 XR41 TY40 FL40 FL42".split()

    def make(name):
        *args, z = grids[name[:2]]
        return interpolation(*args, int(name[2]), z - int(name[3]))

    equations = {name: make(name) for name in sorted(set(main + final))}

    def monomials(degree, firsts):
        for i in range(degree // 3 + 1):
            for j in range((degree - 3*i) // 2 + 1):
                for a in combinations_with_replacement(third, i):
                    for b in combinations_with_replacement(second, j):
                        for c1 in combinations_with_replacement(firsts, degree - 3*i - 2*j):
                            yield sp.prod(a + b + c1)

    def span(tag, firsts, scope, substitution, degree, targets, expected):
        variables = tuple(firsts) + second + third + fourth

        def poly(expr):
            return sp.Poly(expr, *variables, domain=sp.QQ)

        source = []
        for name in scope:
            base = poly(equations[name].xreplace(substitution))
            for term in monomials(degree - int(name[2]), firsts):
                source.append((base * poly(term)).as_dict())
        extra = [poly(z.xreplace(substitution)).as_dict() for z in targets]
        result = len(source), rank(source), rank(source + extra)
        print(f"{tag:24} rows, rank, augmented rank {result}", flush=True)
        assert result == (expected[0], expected[1], expected[1])

    f, g, ell = 19*B-18*D, 19*B-18*V, 19*B+18*D-36*S
    span("Two factors", [A, B, S, D, U, V], main, {}, 4,
         [U*f*g*ell, U*g*((A-U)**2 - (V-S)**2)], (157, 151))
    span("g = 0, weight 3", [A, S, D, U, V], q+c, {B: 18*V/19}, 3,
         [U*(1009*D**2 - 2664*D*S + 612*D*V + 323*H - 380*K +
             2664*S*V + 380*U**2 + 40*U*V - 1618*V**2)], (27, 27))
    span("g = 0, weight 5", [A, S, D, U, V], main, {B: 18*V/19}, 5,
         [U*f*(D-V)*(19*A**2 - 2*A*U + U**2 - 19*(V-S)**2)], (473, 405))
    for sig in (1, -1):
        span(f"ell = 0, sign {sig}", [S, D, U, V], main,
             {B: 18*(2*S-D)/19, A: U + sig*(V-S)}, 5,
             [U*f*(D-S)*(D-sig*U-V)*(D-2*S+sig*U+V)], (347, 287))
    aligned = {B: sp.Integer(0), D: sp.Integer(0), S: -C, V: A-C-U}
    residuals = [20*(A-C)**2 + 17*H - 20*K,
                 -6184*A**2 + 380*A*C - 6850*C**2 + 190*H + 190*K + 703*R]
    span("Aligned, weight 3", [A, C, U], q+c, aligned, 3,
         [U*residuals[0], V*residuals[1]], (19, 19))
    linear = [equations[name].xreplace(aligned) for name in q] + residuals
    assert sp.linear_eq_to_matrix(linear, [X, T, Y, R, J, K])[0].rank() == 6
    values = [3600*A**2 + 4000*C**2 - 190*H, 3620*A**2 + 3600*C**2 - 190*H,
              3600*A**2 + 3620*C**2 - 190*H, 3240*A**2 + 3600*C**2 - 190*H,
              380*H, 380*(A-C-2*U)**2 + 323*H, 380*(A-C)**2 + 323*H]
    aligned.update(zip(second, [x/380 for x in values]))
    assert all(sp.expand(row.xreplace(aligned)) == 0 for row in linear)
    span("Aligned, weight 4", [A, C, U], final, aligned, 4,
         [(19*H - 120*(A-C)**2)*(19*H - 120*(A+C)**2)], (25, 25))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Rerun without -O to enable exact assertions.")
    location = module_path()
    check_double(location)
    check_equal(location)
    check_scalars()
    check_algebra()
    print("All checks passed.")
