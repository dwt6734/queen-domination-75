"""A second, integer-only check of the board witness and the last three tables.

Run with Python 3. No solver, Lean executable or third-party package is needed.
The Lean proof is independent of this script. The script only audits the
specific numerical claims indicated in its output.
"""
from pathlib import Path
from ast import literal_eval
from re import findall
from itertools import product
import sys

if not __debug__:
    sys.exit("This program requires Python assertions.")
ROOT = Path(__file__).resolve().parents[1] / "Queen75"


def check_witness():
    text = (ROOT / "Witness.lean").read_text()
    pairs = literal_eval(text.split("def near : List Cell :=")[1].split("def witness")[0].strip())
    assert "def witness := (37,0) :: near" in text
    cells = set(product(range(75), repeat=2))
    assert len(pairs) == len(set(pairs)) == 38
    for add in (False, True):
        occupied = set(pairs) | ({(37, 0)} if add else set())
        assert occupied <= cells and len(occupied) == 38 + add
        reached = set(occupied)
        for x, y in occupied:
            for dx, dy in product((-1, 0, 1), repeat=2):
                if not (dx or dy):
                    continue
                q = x + dx, y + dy
                while q in cells and q not in occupied:
                    reached.add(q)
                    q = q[0] + dx, q[1] + dy
        assert cells - reached == (set() if add else {(16, 0), (58, 0)})
        print(f"{len(occupied)} queens, {len(reached)} dominated, missed {sorted(cells-reached)}")


def weighted(fn, start, end, step=1):
    return sum(fn(abs(z)) for z in range(start, end + 1, step))


def check_table(path, family, a):
    text = path.read_text()
    short = a - 18
    long = 2 * a - 18
    marks = set()
    blocks = text.split("private def c")[1:]
    assert blocks
    margin = None
    for number, block in enumerate(blocks):
        encoded = block.split("⟨⟨[],[],")[1].split("⟩")[0]
        cap, pf, pu, pv, cost, ht, hr, ws = literal_eval("(" + encoded + ")")

        def digit(p, i):
            return (p >> (32 * i)) % 2**32

        def f(x):
            return min(cap, digit(pf, x))

        def u(z):
            return digit(pu, z) - 10**9

        def v(z):
            return digit(pv, z) - cost

        assert ht >= cap and hr >= cap and cap >= 0
        assert all(t >= 0 and z in range(short, a+1, 2) and w >= 0 for t, z, w in ws)
        for j in range(2 * (76 - a) + 1):
            assert v(j) + cost >= sum(w for t, z, w in ws if j in {abs(t-z), t+z})
        for y in range(77 - a):
            for x in range(y + 1):
                assert u(y+x) + u(y-x) <= f(x) + f(y)
                if (x + y) % 2:
                    assert v(y+x) + v(y-x) <= f(x) + f(y)
        weights = {r: sum(w for t, z, w in ws if t == r) for r in range(77-a)}

        def dt(r):
            return max(0, ht - f(r) - weights[r])

        def dr(r):
            return max(0, hr - f(r) - weights[r])

        xs = findall(r'private def ms[^ ]+ : List Mark := (\[.*?\])', block)
        assert xs, path
        for n, x, y in (m for s in xs for m in literal_eval(s)):
            marks.add((n, x, y))
            base = (2*weighted(u, -16, 16, 2) + 4*weighted(f, short, a, 2) -
                    2*weighted(f, -55, 55) - 38*cost + 18*(ht+hr) -
                    2*(f(n)+sum(w for _, z, w in ws if z == n)) -
                    2*weighted(dt, abs(y)-16, abs(x), 2) -
                    2*weighted(dr, abs(x)-16, abs(y), 2))

            def adjusted(z, difference):
                i, j = abs(y-z), abs(x+z if difference else x-z)
                t = dt(i) if i+16 < abs(y) and i+24 >= abs(x) else 0
                r = dr(j) if j+16 < abs(x) and j+24 >= abs(y) else 0
                return u(abs(z)) - t - r

            def d(z):
                return adjusted(z, True)

            def s(z):
                return adjusted(z, False)

            bound = 2 * (76-a)
            labels = [z for z in range(-bound, bound+1) if z%4 == (0 if family == 'UnequalABC' else 2)]
            first = -18 if n == a else 18
            options = []
            if family != 'Odd':
                options.append(2*min(map(d, labels)) + s(first) + s(-long))
            if family == 'FourthABC':
                options.append(d(18) + d(-18) + min(map(s, labels)) + s(first))
            if family != 'UnequalABC':
                options.append(d(long) + d(-long) + min(map(s, labels)) + s(-long))
            gap = base + min(options)
            if family == 'FourthABC' and (a,n,x,y,number) == (24,24,23,19,0):
                assert (cap,cost,ht,hr) == (5000000,2500002,7332453,7622829)
                terms = (2*weighted(u,-16,16,2),4*weighted(f,short,a,2),18*(ht+hr),
                         2*weighted(f,-55,55),38*cost,f(n),sum(w for _,z,w in ws if z==n),
                         2*weighted(dt,abs(y)-16,abs(x),2),2*weighted(dr,abs(x)-16,abs(y),2))
                assert terms == (169999948,192152116,269195076,431932412,95000076,
                                 3038029,1259154,20589920,9973020)
                assert (base,min(map(d,labels)),min(map(s,labels)),gap) == (65257346,-6638206,-6638206,57012621)
                assert options == [-8244725,1927635,-5064268]
                print('Worked example c24_0',terms,base,options,gap)
            assert gap > 0, (path, n, x, y, gap)
            margin = gap if margin is None else min(margin, gap)

    candidates = 0
    tops = [t for t in range(a-75, 76-a, 2) if abs(t) >= 17]
    for n, x, y in product((a, short), tops, tops):
        if not (abs(y) <= abs(x) <= abs(y)+4 and (n == a or abs(x) <= 73-a)):
            continue
        candidates += 1
        flip = abs(x) == abs(y)+4 or (
            family == 'UnequalABC' and abs(x) == abs(y)+2 and x%4 == y%4)
        assert (n, x, y) in marks or (flip and (n, x, -y) in marks), (path, n, x, y)
    print(f"{path.stem:20s}  {len(blocks):3d} certificates  {len(marks):4d} marks  minimum slack {margin}")
    return len(blocks), len(marks), candidates, margin


if __name__ == "__main__":
    check_witness()
    for family in ('FourthABC', 'UnequalABC', 'Odd'):
        checks = []
        for a in (range(23,38,2) if family == 'Odd' else range(24,37,2)):
            checks.append(check_table(ROOT/f"{family}Data{a}.lean", family, a))
        certs, marks, full, margins = zip(*checks)
        counts = (sum(full),sum(marks),sum(certs),min(margins))
        print("Summary",family,*counts)
