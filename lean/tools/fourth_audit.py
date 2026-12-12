"""Audit the 28 common-list certificate modules using only Python integers.

Run python3 tools/fourth_audit.py at the project root. This is an independent
arithmetic cross-check of the literal data. Lean proves the reduction to
these inequalities and also verifies them inside its kernel.
"""

from ast import literal_eval
from pathlib import Path
import re


def audit(radius, index):
    name = f"FourthLPData{radius}_{index}"
    text = (Path("Queen75") / (name + ".lean")).read_text()
    long = 2 * radius - 18
    pair = [(18, -18), (long, -long), (18, long), (18, -long)][index]
    labels = (*range(-16, 17, 2), *pair)
    legal = {abs(k) for k in labels}
    zs = [z for z in range(-radius, radius + 1, 2) if abs(z) >= radius - 18]
    top = 76 - radius
    checks = re.findall(r": Trial := ⟨⟨(.*?)⟩,(-?\d+)⟩", text, re.S)
    assert checks
    axes, margins = [], []
    for contents, missing in checks:
        xs, ys, cap, a, b, c, cost, ht, hr, triples = literal_eval("(" + contents + ")")
        axes.append((set(xs), set(ys)))
        miss = int(missing)

        def digit(table, z):
            return (table >> (32 * abs(z))) & 0xffffffff

        def f(z):
            return min(cap, digit(a, z))

        def u(z):
            return digit(b, z) - 1_000_000_000

        def v(z):
            return digit(c, z) - cost

        def deficit(x, h):
            reward = sum(w for t, _, w in triples if t == abs(x))
            return max(0, h - f(x) - reward)

        assert ht >= cap and hr >= cap
        assert all(z in zs and w >= 0 for t, z, w in triples)
        for z in zs:
            assert f(z) + sum(w for _, t, w in triples if t == abs(z)) <= miss
        for k in range(2 * top + 1):
            charge = sum(w for t, z, w in triples if k in (t + z, abs(t - z)))
            assert charge - cost <= v(k)
        for x in range(top + 1):
            for y in range(x, top + 1):
                if (y - x) % 2:
                    assert v(y - x) + v(y + x) <= f(x) + f(y)
                if y - x in legal and y + x in legal:
                    assert u(y - x) + u(y + x) <= f(x) + f(y)
        margin = 2 * sum(map(u, labels)) + 2 * sum(map(f, zs)) + 18 * (ht + hr)
        margin -= sum(deficit(x, ht) for x in xs) + sum(deficit(y, hr) for y in ys)
        margin -= 2 * sum(map(f, range(-55, 56))) + 38 * cost + 2 * miss
        assert margin > 0
        margins.append(margin)

    def hit(t, r):
        return r - t in labels or r + t in labels

    relevant = 0
    odd = range(1 - top, top, 2)
    for m in range(1, top, 2):
        for high in range(m + 16, top, 2):
            rs = {r for r in odd if hit(m, r) and hit(high, r)}
            if len(rs) < 18:
                continue
            relevant += 1
            ts = {t for t in odd if m <= abs(t) <= high and sum(hit(t, r) for r in rs) >= 18}
            assert any(ts <= cols and rs <= rows for cols, rows in axes)
    return len(checks), relevant, min(margins)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertion checks enabled")
    results = [audit(a, p) for a in range(24, 37, 2) for p in range(4)]
    for i in range(4):
        counts, supports, margins = zip(*results[i::4])
        print("Common", i, sum(supports), sum(counts), min(margins))
    counts, supports, margins = zip(*results)
    print(f"{sum(counts)} certificates, {sum(supports)} admissible support pairs,"
          f" smallest integer margin {min(margins)}")
