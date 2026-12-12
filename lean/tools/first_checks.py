#!/usr/bin/env python3
"""Independent exact-integer checks for Section 3 of the Queen75 article.

Run from the Lean project root with Python 3.9 or later:
    python3 tools/first_checks.py

Only standard-library modules are needed. No files are written. Two literal
Lean tables are read as data after regenerating their entries independently.
The script checks the specified numerical steps. For the symbolic reductions
and the remaining proof trees and matching certificates, see the Lean proof.
"""

from ast import literal_eval
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path


def require(test, *context):
    """Keep checks active under python -O, and report a failing input."""
    if not test:
        raise ValueError(context)


def norm(xs):
    return sum(x * x for x in xs)


def signed(radii):
    return tuple(x for r in radii for x in (-r, r))


def read_table(module, name):
    # The two files use ordinary integer list and pair literals.
    text = (Path("Queen75") / (module + ".lean")).read_text(encoding="utf-8")
    header = "\ndef " + name + " :"
    block = text.split(header, 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
    return literal_eval(block.strip())


def orthodox_checks():
    """Check the cutoffs and replacement costs in AllOdd, Even and AZero."""
    require(norm(range(-37, 38)) == 35150, "board norm")
    require(norm(range(-36, 37, 2)) == 16872, "even norm")
    E = [norm(range(-4 * k, 4 * k + 1, 4)) for k in range(19)]
    O = [norm(range(-70 + 4 * k, 71 - 4 * k, 4)) for k in range(19)]
    residual = [73112 - E[k] - O[k] - E[17 - k] - O[18 - k]
                for k in range(18)]
    bounded = {v for v in residual if 0 <= v <= 3 * 74**2}
    require(bounded == {3944, 10280, 16040}, "zero-sum residuals", bounded)
    # Direct check of the bounded triples, independent of the modular proof.
    for x, y in product(range(-74, 75), repeat=2):
        if abs(x + y) <= 74:
            require(norm([x, y, x+y]) not in bounded, "zero-sum triple", x, y)
    require(all(E[k] + O[k] != 33744 for k in range(19)), "strict cover")
    require(len({x*x % 74 for x in range(37)}) == 37, "squares mod 74")

    for a in range(1, 20):
        L = 2*a - 2
        K = 35 - L
        gap = 16872 - 2*norm(range(-L, L+1, 2)) - 2*norm(range(-K, K+1, 2))
        require(gap == -148*(2*a*a-39*a+133) and gap != 0, "gap", a)
        if 3 <= a <= 17:
            for delta in (K+2, L-K):
                target = 2*gap + delta*delta
                require(target not in {p*p for p in range(73)},
                        "two replacements", a, delta)
        if L == 12:
            require(gap == 6216 > 4*36**2, "positive extra")
        if L == 18:
            require(gap == 8436 > 3*36**2 + 2*(20**2-18**2), "zero extra")
    print("Orthodox cutoffs, residual triples and replacement energies passed")


def mixed_orthodox_checks():
    """Recompute both one-parameter tables in CrossArithmetic."""
    def z(i):
        return (-1)**i * (2*i+1)

    nonsquares = {3268, 15364, 4132}
    require(all(isqrt(n)**2 != n for n in nonsquares), "discriminants")
    for eps in (0, 1):
        u = 1 - 2*eps
        for p in range(37-eps):
            q = 36-eps-p
            B = sum(map(z, range(p))) - sum(map(z, range(q)))
            E = 2*(norm(map(z, range(p))) + norm(map(z, range(q))))
            T = B + z(p) - z(q)
            M = u*T + B
            H = 70300 + 2*u*T*T - E - z(p)**2 - z(q)**2
            D = 2*H - M*M
            require(D < 0 or D > (146-abs(M))**2 or D in nonsquares,
                    "same direction", eps, p, D)
            if eps == 0:
                require(E + 2*z(p)**2 + 2*(B+z(p))**2 != 70300,
                        "opposite directions", p)
            else:
                require(abs(z(p)+z(q)) < 74 and abs(z(p+1)+z(q)) == 74
                        and z(p+1)+z(q) == -(z(p)+z(q+1)), "boundary", p)
                for i, j in product((0, 1), repeat=2):
                    T = B + z(p+i) - z(q+j)
                    cost = E + norm([z(p+i), z(q+i), z(q+j), z(p+j)])
                    require(cost != 70300 - 2*T*T, "interior", p, i, j)
    print("Mixed orthodox tables passed for 37 and 36 parameter values")


def coefficient(a, b, k):
    """Coefficient of t^k in (1-t)^a (1+t)^b."""
    return sum((-1)**j * comb(a, j) * comb(b, k-j)
               for j in range(max(0, k-b), min(k, a)+1))


def reflection_checks():
    """Use binomial sums for the ranks in ReflectRank and FortyShort."""
    total = 0
    for k, a in [(8, 10), (10, 12), (18, 20), (38, 40),
                 (9, 10), (19, 20), (19, 18)]:
        short = a == 18
        for r in range(1, 20 if short else a):
            def P(i):
                return coefficient(k, k, a-1-i+r)

            def Q(i):
                return (coefficient(k-r, k, a-1-i) -
                        coefficient(k, k-r, a-1-i))

            if r > k:
                determinant = P(2)
            elif r == 1 or r % 2 == 0 or (short and r == 19):
                determinant = Q(2 if r == (4 if short else k) else 0)
            else:
                determinant = P(0)*Q(2) - Q(0)*P(2)
            require(determinant != 0, "reflection rank", k, a, r)
            total += 1
    print("Reflection ranks passed for", total, "orders including the short axis")


def square_checks():
    """Regenerate the radius table and the two-completion deletion list."""
    pairs = defaultdict(list)
    for A in range(19, 38):
        pool = range(1 if A % 2 else 2, A, 2)
        for B in combinations(pool, 9):
            if any(abs(A-(x-y)) not in B and abs(A-(x+y)) not in B
                   for y, x in combinations(B, 2)):
                continue
            for chosen in product(*[(A-y, A+y) for y in B]):
                if all(x-y in chosen or x+y in chosen for y, x in combinations(B, 2)):
                    pairs[B + (A,)].append(tuple(sorted(chosen)))

    computed = Counter((z, k) for z in pairs for k in pairs[z])
    listed = Counter((tuple(z), tuple(k)) for z, k in read_table("RadiiTable", "table"))
    require(len(computed) == 88 and all(v == 1 for v in computed.values()),
            "square count", len(computed))
    require(computed == listed, "RadiiTable disagreement", computed-listed, listed-computed)

    triples = []
    for z, sets in pairs.items():
        if z[0] % 2:
            continue
        choices = [{0, *signed(k)} for k in sets]
        for K in choices:
            for h in signed(z):
                triples.append((z, h, tuple(sorted(K))))
            for J in choices:
                for u, v in product(K-J, J-K):
                    if u < v:
                        labels = (K - {-u}) | {v}
                        triples.append((z, -(u+v)//2, tuple(sorted(labels))))
    require(len(triples) == 528, "deletion count", len(triples))
    catalogue = {(tuple(z), h, tuple(labels))
                 for z, cases in read_table("LiftTest", "catalog")
                 for labels, holes in cases for h in holes}
    require(set(triples) == catalogue, "LiftTest disagreements", set(triples)^catalogue)
    print("Regenerated 88 square covers and 528 deletion entries, both tables agree")
    return triples


def weight_checks():
    """Check the charge inequality on the full board-coordinate range."""
    def pay(A, F, s):
        lo, hi = (A-18, A) if (s-A) % 2 == 0 else (F-17, F-1)
        return 0 if lo <= abs(s) <= hi else min(s*s, 400)

    require(2*norm(range(1, 20)) + 36*400 == 19340, "capped square sum")
    require(2*norm(range(1, 18, 2)) == 1938, "red weight")
    count = 0
    for A, F in product(range(27, 37), range(28, 39)):
        if (A-F) % 2:
            continue
        centres = (A-F, F-A, A+F-18, 18-A-F)
        earned = {}
        total_credit = 0
        for l in range(-148, 149, 2):
            mu = sum(abs(l-c) <= 18 for c in centres)
            credit = l*l if abs(l) <= 18 else 0
            if A == 27 and abs(l) == 18 + abs(A-F):
                credit += 800
            total_credit += credit
            earned[l] = max(0, 800*mu-credit)
        require(total_credit <= 2280 + 1600*(A == 27), "credit", A, F)
        for s in range(-74, 75):
            for t in range(-74+s % 2, 75, 2):
                cost = 2*(pay(A, F, s)+pay(F, A, t)) + earned[t-s]+earned[t+s]
                require(cost <= 3200, "charge", A, F, s, t, cost)
                count += 1
    print("Capped square inequality passed for", count, "parameter and point choices")


def quartic_checks():
    """Scan q directly to avoid relying on the CRT reduction in QuarticEnd."""
    residues = {m: {x*x % m for x in range(m)} for m in (81, 143, 31)}
    pairs, survivors = [], []
    lo, hi = 380*70300, 380*76300
    for z in (19, 57):
        for w in range(1, 74, 2):
            offset = 7230*w*w + 6870*z*z
            if w % 19 == 0 or offset > hi or offset + 6*500000 < lo:
                continue
            pairs.append((z, w))
            for q in range(0, 500001, 5):
                if (4*q+w*w) % 19 or not lo <= 6*q+offset <= hi:
                    continue
                D = 3*(-q+30*w*w+90*z*z)*(331*q-55530*w*w+15810*z*z)
                if D < 0 or D % 14300:
                    continue
                if any(D//14300 % m not in sq for m, sq in residues.items()):
                    continue
                v = min(w % 38, -w % 38)
                numerator = 6*q + offset - 1500*v*v
                require(numerator % 380 == 0, "integral R", z, w, q)
                R = numerator//380 - 70300
                survivors.append((z, w, q, v, R))
    require(pairs == [(19, 55), (19, 59)] +
            [(57, w) for w in (15, 17, 21, 23, 25, 27, 29)], "quartic pairs", pairs)
    require(survivors == [(57, 23, 145080, 15, -94),
                          (57, 25, 153720, 13, 2090),
                          (57, 27, 163080, 11, 4406)], "quartic survivors", survivors)
    mod25 = {norm([x, y, -x-y]) % 25 for x, y in product(range(25), repeat=2)}
    for _, _, _, _, R in survivors:
        if 0 <= R <= 4300:
            for t in (-1, 0, 1):
                require((R-1950*t*t) % 25 not in mod25, "triple residue", R, t)
    print("Quartic sieve passed for 9 pairs and correction values -94, 2090, 4406")


def mixed_grid_checks(triples):
    """Directly test the two omitted rows and top nine radii of the mixed grid.

    Build the allowed radii for each possible omission in one pass. This
    checks the precise inequalities without the coarse energy filter in Lean.
    """
    families = defaultdict(lambda: defaultdict(set))
    for z, h, H in triples:
        families[z][H].add(h)
    count = 0
    for z, labels in families.items():
        Z = signed(z)
        base = 3*norm(Z)

        def allowed(d):
            # H must cover the rows translated by d with k deleted.
            # The hole k belongs to J, which is paired with H only later.
            cases = []
            for H, holes in labels.items():
                table = {x: set() for x in Z}
                for w in range(1, 38, 2):
                    missed = [x for x in Z if x+d-w not in H and x+d+w not in H]
                    if not missed:
                        for radii in table.values():
                            radii.add(w)
                    elif len(missed) == 1:
                        table[missed[0]].add(w)
                if any(len(radii) >= 9 for radii in table.values()):
                    for h in holes:
                        axis = [x for x in Z if x != h]
                        cases.append((h, H, table, min(axis), max(axis)))
            return cases

        for d in range(1, 74, 2):
            # Swapping the two triples replaces d by -d and leaves the test invariant.
            for left, right in product(allowed(d), allowed(-d)):
                h, H, A, a, b = left
                k, J, B, c, e = right
                if e+d-a > 74 or c+d-b < -74:
                    continue
                possible = sorted(A[k] & B[h])
                if len(possible) < 9:
                    continue
                limit = (base + 2*norm(possible[-9:]) + norm(H) + norm(J)
                         - h*h - k*k + 19*d*d + d*((sum(J)-k)-(sum(H)-h)))
                require(limit < 70300, "mixed 38 by 38 grid", z, h, k, H, J, d, limit)
                count += 1
    print("Mixed 38 by 38 exclusion passed,", count, "direct energy comparisons")


def main():
    orthodox_checks()
    mixed_orthodox_checks()
    reflection_checks()
    triples = square_checks()
    weight_checks()
    quartic_checks()
    mixed_grid_checks(triples)
    print("All selected Section 3 checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This program requires assertions.")
    main()
