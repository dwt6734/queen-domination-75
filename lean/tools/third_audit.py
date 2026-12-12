"""Independent arithmetic checks for the two 20 by 19 profiles.

From the Lean project directory run
    python3 tools/third_audit.py
The default checks use only the Python standard library. Add --algebra to
reproduce the polynomial elimination in the paper using SymPy. The Lean
proof does not depend on this program or on SymPy.
"""

from argparse import ArgumentParser
from ast import literal_eval
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

SOURCE = Path("Queen75")


def module(name):
    return (SOURCE / (name + ".lean")).read_text(encoding="utf-8")


def coeff(d, s, k):
    """Coefficient of z**k in (1-z)**d (1+z)**s."""
    return sum((-1)**j * comb(d, j) * comb(s, k-j)
               for j in range(max(0, k-s), min(d, k)+1))


def quota_tests():
    for a, b in [(10, 9), (9, 10), (10, 11), (11, 10), (11, 9)]:
        l = a+b-2
        assert all(coeff(i, l-i, a-1) for i in range(l+1))
    assert all(coeff(i, 18-i, 9) for i in range(0, 19, 2))


def square_tests():
    """Read the 88 rows, check every cover and both conditional shape tests.

    Exhaustiveness of this input table is the separate Lean theorem
    Queen75.Radii.classified.
    """
    table = literal_eval(module("RadiiTable").split(":=", 1)[1].split("\n\n", 1)[0].strip())
    assert len(table) == len({(tuple(x), tuple(k)) for x, k in table}) == 88
    for x, k in table:
        assert len(x) == 10 and x == sorted(set(x)) and x[0] > 0 and x[-1] <= 37
        assert len(k) == 9 and k == sorted(set(k)) and k[0] > 0
        assert all(l % 2 == 0 for l in k)
        A = x[-1]
        assert all(t % 2 == A % 2 for t in x)
        assert all(z-y in k or z+y in k for y, z in combinations(x, 2))
        band = x == list(range(A-18, A+1, 2))
        members = {0, *k, *(-i for i in k)}
        multiple_count = sum(i % 3 == 0 for i in members)
        if A % 2 == 0:
            if not band:
                assert multiple_count >= 17
                continue
            assert multiple_count <= 16 and 20 <= A <= 36
        elif not band:
            continue
        elif A == 19:
            for d, s in product(members, repeat=2):
                if (s-d) % 4 == 2:
                    assert abs(s-d) <= 34
            continue
        assert set(range(-16, 17, 2)) <= members
        assert members <= set(range(-18, 19, 2)) | {2*A-18, 18-2*A}
    print("Checked coefficient tests and all 88 square-table rows.")


def subset_tests():
    counts = [0]*5
    survivors = []
    bands, exceptional = [], []
    for z in combinations(range(-35, 38, 4), 10):
        counts[0] += 1
        if sum(z) % 10:
            continue
        counts[1] += 1
        g = sum(z)//10
        if sum((i-g)**3 for i in z):
            continue
        counts[2] += 1
        # Successively multiply by (1-i*t)^(-1) through degree four.
        x = [1, 0, 0, 0, 0]
        for i in z:
            for j in range(1, 5):
                x[j] += i*x[j-1]
        h, k = x[2], x[4]
        n = -(9424800*g**4 - 85420*g*g*h + 177*h*h + 25*k)
        d = 3300*g*g - 15*h
        if (not d and n) or (d and n % d):
            continue
        counts[3] += 1
        if d and (n//d < 0 or n//d % 3 == 2):
            continue
        counts[4] += 1
        survivors.append(list(z))
        A = max(map(abs, z))
        if {abs(t) for t in z} == set(range(A-18, A+1, 2)):
            bands.append(A)
        else:
            assert all(i % 3 != 0 for i in z)
            exceptional.append(z)
    models = module("ThirdMCheck").split("def models", 1)[1].split(":=", 1)[1]
    assert literal_eval(models.split("def numer", 1)[0].strip()) == survivors
    assert sorted(bands) == list(range(19, 38, 2)) and len(exceptional) == 4
    assert counts == [92378, 18478, 776, 22, 14]
    print("Subset counts", *counts)


def audit_radius(A):
    """Recompute every packed inequality and the coverage of actual extrema."""
    n = 55 if A % 2 else 48
    source = module("Third" + ("Open" if A % 2 else "Even") + "Data" + str(A))
    trials = re.findall(r"private def (c\d+_\d+) : Trial := ⟨⟨(.*?)⟩,(-?\d+)⟩",
                        source, re.S)
    names = source.split(f"def trials{A} := [", 1)[1].split("]", 1)[0]
    assert [name for name, _, _ in trials] == re.findall(r"c\d+_\d+", names)
    assert trials
    Z = set(range(A-18, A+1, 2))
    magnitudes = set(range(0, 19, 2)) | {2*A-18}

    def digit(table, i):
        return (table >> (32*abs(i))) & 0xffffffff

    pools, margins = [], []
    for name, record, loss in trials:
        X, Y, F, B, U, V, C, ht, hr, weights = literal_eval("(" + record + ")")

        def f(i):
            return min(F, digit(B, i))

        def u(i):
            return digit(U, i) - 10**9

        def v(i):
            return sum(w for a, z, w in weights if i in (abs(a-z), a+z)) - C

        def reward(i):
            return sum(w for a, z, w in weights if abs(i) == a)

        assert 0 <= min(F, U, B, V)
        assert ht <= F and max(f(z) for z in Z) <= int(loss)
        assert all(z in Z and a >= 0 and w >= 0 for a, z, w in weights)
        for i in range(2*n+1):
            assert v(i) <= digit(V, i)-C
        for x in range(n+1):
            for y in range(x, n+1):
                if x in Z and y in Z:
                    continue
                if y-x in magnitudes and y+x in magnitudes:
                    assert u(y-x) + u(y+x) <= f(x) + f(y)
                if (x+y) % 2:
                    assert digit(V, y-x) + digit(V, y+x) - 2*C <= f(x) + f(y)
        base = sum(u(i) for i in range(-16, 17, 2)) + 2*min(u(18), u(2*A-18))
        margin = (2*base + 4*sum(f(z) for z in Z) + 18*(ht+hr)
                  - sum(max(0, ht-f(i)) for i in X)
                  - sum(max(0, hr-f(i)-2*reward(i)) for i in Y)
                  - 2*sum(f(i) for i in range(-55, 56)) - 38*C - F - int(loss))
        assert margin > 0, name
        pools.append((set(X), set(Y)))
        margins.append(margin)

    total = split = 0
    for m in range(1-A % 2, 75-A, 2):
        for M in range(m+16, 75-A, 2):
            total += 1
            T = {i for i in range(-M, M+1, 2) if abs(i) >= m}

            def covered(missing):
                def hits(r, a):
                    return any(abs(k) in magnitudes and k != missing
                               for k in (r-a, r+a))
                # Opposite parity to A, so 76-A rounds down to 75-A.
                R = {r for r in range(A-75, 76-A, 2) if hits(r, m) and hits(r, M)}
                return len(R) < 18 or any(T <= X and R <= Y for X, Y in pools)

            if not covered(None):
                split += 1
                for lost in (18, 2*A-18, 18-2*A):
                    assert covered(lost), (A, m, M, lost)
    print(f"{A:3} {len(trials):5} {total:5} {split:5} {min(margins):10}")
    return len(trials), total, split, min(margins)


def check_algebra():
    """Generate all equations from binomial coefficients and pivot exactly."""
    from sympy import Rational, expand, symbols
    g, b = symbols("g b")
    x, y, t, d, s = [[1, *symbols(f"{v}1:5")] for v in "xytds"]
    x[1], y[1], t[1], d[1], s[1] = 10*g, g, -g, b, -b
    rows = {}
    for r in range(1, 5):
        for k in range(10-r, 10):
            for prefix, sign, axis in [("P", 1, y), ("Q", -1, t)]:
                rows[f"{prefix}{r}{k}"] = expand(sum(
                    d[m]*s[n]*sign**i*x[i]*axis[r-m-n-i]*coeff(10-m, 8-n, k+i)
                    for m in range(r+1) for n in range(r-m+1)
                    for i in range(r-m-n+1)))
    assert rows["P19"] == rows["Q19"] == 0

    def pivot(row, variable, coefficient):
        assert row.coeff(variable) == coefficient
        value = expand(-row.subs(variable, 0)/coefficient)
        assert expand(row.subs(variable, value)) == 0
        for key in rows:
            rows[key] = expand(rows[key].subs(variable, value))
        return value

    for key, variable, coefficient in [
        ("P29", y[2], -140), ("Q29", t[2], -140), ("P28", d[2], 70),
        ("P37", y[3], 112), ("Q37", t[3], 112), ("P38", d[3], Rational(315, 8))
    ]:
        pivot(rows[key], variable, coefficient)
    x3 = pivot(rows["Q38"], x[3], Rational(-441, 2))
    s2 = pivot(rows["P39"], s[2], 4*g/7)
    assert expand(10*s2-7*(-455*b*b-15960*g*g+72*x[2])) == 0
    assert expand(x3.subs(s[2], s2)-12*g*x[2]+440*g**3) == 0
    aux = expand(rows["P47"]-rows["Q47"]+4*(rows["P46"]-rows["Q46"]))
    assert expand(aux-8*g*(10*s[3]-7175*b**3-246330*b*g*g+1134*b*x[2])) == 0
    pivot(aux, s[3], 80*g)
    residual = sum(c*(rows[f"P4{k}"]+rows[f"Q4{k}"])
                   for k, c in enumerate([-48, 25, 64, 36], 6))
    expected = ((3300*g*g-15*x[2])*(9*b)**2 + 9424800*g**4
                - 85420*g*g*x[2] + 177*x[2]**2 + 25*x[4])
    assert expand(5*residual+672*expected) == 0
    print("Verified the exact pivots and degree-four identity.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so arithmetic checks are active.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--algebra", action="store_true", help="Also run SymPy elimination")
    args = parser.parse_args()
    quota_tests()
    square_tests()
    subset_tests()
    print("  A certs pairs split min-margin")
    results = [audit_radius(A) for A in [*range(28, 37, 2), *range(21, 38, 2)]]
    assert [sum(c) for c in list(zip(*results))[:3]] == [158, 1570, 7]
    assert min(r[3] for r in results) == 3386
    if args.algebra:
        check_algebra()


if __name__ == "__main__":
    main()
