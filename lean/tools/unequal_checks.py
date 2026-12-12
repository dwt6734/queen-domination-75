"""Independent arithmetic checks for the unequal split in the Queen75 paper.

Run with Python 3.10+ for the finite checks. Add --algebra to verify the
power-sum identities by exact elimination with SymPy (tested with 1.14.0).
No generated tables or Lean files are needed. This is a cross-check only.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt

COEFFICIENTS = (
    (44100, 35700, 35280, 35, 121275, 23800, 23520),
    (176275, 56650, 107660, 55, 583975, 53600, 251440),
)


def numerators(nu, Q, W, t):
    a, b, c, d, e, f, g = COEFFICIENTS[nu]
    z = 4*t**2
    return (
        a*z*z - b*z*W - c*z*Q - 275*W**2 + 42280*Q*W + 43806*Q**2,
        d*z - 20*W + 112*Q,
        785*t**3 - 30*t*W - 42*t*Q if nu else 245*t**3,
        e*z*z - f*z*W - g*z*Q - 38100*W**2 + 79520*W*Q + 122304*Q**2,
    )


def algebra():
    import sympy as s
    sums = {a: s.symbols(a + '1:5') for a in 'ruxyfg'}
    for a in 'ru':
        sums[a] = (s.Integer(0), *sums[a][1:])
    r, u, x, y, f, g = sums.values()

    @lru_cache(None)
    def symmetric(a, h, sign):
        if h == 0:
            return s.Integer(1)
        return s.expand(sign * sum(sums[a][i-1] * symmetric(a, h-i, sign)
                                   for i in range(1, h+1)) / h)

    def row(order, k, v, w, sign):
        value = 0
        for i in range(order+1):
            for j in range(order+1-i):
                for c in range(order+1-i-j):
                    e = order-i-j-c
                    coeff = sum((-1)**p * comb(10-i, p) * comb(8-j, k+c-p)
                                for p in range(11-i) if 0 <= k+c-p <= 8-j)
                    value += (coeff * sign**i * symmetric('f', i, -1)
                              * symmetric('g', j, -1) * symmetric(v, c, 1)
                              * symmetric(w, e, 1))
        return s.expand(value)

    solved = {}
    determinants = []
    for order, names in enumerate(('xy', 'uxyf', 'ruxyfg', 'ruxyfg'), 1):
        rows = [row(order, k, v, w, sign).subs(solved)
                for v, w, sign in [('r', 'y', 1), ('u', 'x', -1)]
                for k in range(10-order, 10)]
        variables = [sums[a][order-1] for a in names]
        matrix, rhs = s.linear_eq_to_matrix(rows[:len(names)], variables)
        determinants.append(matrix.det())
        solved.update(zip(variables, matrix.inv()*rhs))

    assert determinants == [-19600, 2160900, s.Rational(-94119200, 9), 3241350]
    F, G, Q, W = f[0], g[0], r[1], g[1]
    delta = F*G*(-35*F**2 - 45*G**2 + 10*W + 14*Q)
    for eq, target in zip(rows[6:], [3*delta/70, -3*delta/5]):
        assert s.expand(eq.subs(solved) - target) == 0
    assert s.expand(solved[u[1]] - Q) == 0
    assert s.expand(solved[r[2]]) == s.expand(solved[u[2]]) == 0
    t = s.Symbol('t')
    for nu in (0, 1):
        given = {F: 0 if nu else 2*t, G: 2*t if nu else 0}
        J, H2, H3, H4 = numerators(nu, Q, W, t)
        values = (t, H2/140, H3/245, H4/1470000)
        for i, expected in enumerate(values):
            assert s.expand(solved[y[i]].subs(given) - expected) == 0
            assert s.expand(solved[x[i]].subs(given) - (2*nu-1)**(i+1)*expected) == 0
        for axis in (r, u):
            assert s.expand(367500*solved[axis[3]].subs(given) - J) == 0
    print('Verified 20 interpolation rows, determinants, residuals and both branches.')


def power(axis, degree=2):
    return sum(t**degree for t in axis)


def scale(axis, sign):
    return tuple(sorted(t*sign for t in axis))


def matching_size(x, y):
    neighbors = defaultdict(set)
    for a, b in product(x, y):
        neighbors[b-a].add(b+a)
    partner = {}

    def augment(d, visited):
        for s in neighbors[d]:
            if s in visited:
                continue
            visited.add(s)
            if s not in partner or augment(partner[s], visited):
                partner[s] = d
                return True
        return False

    for d in neighbors:
        augment(d, set())
    return len(partner)


def major_axes():
    large = defaultdict(list)
    for offsets in combinations(range(2, 37, 2), 9):
        b, rem = divmod(sum(offsets), 10)
        if rem:
            continue
        v = tuple(t-b for t in (0, *offsets))
        if power(v, 3) == 0:
            large[power(v)].append(v)
    pairs = [(r, u) for cls in large.values() for r, u in product(cls, repeat=2)]
    surviving = [(r, u) for r, u in pairs if matching_size(r, u) <= 20]
    equal = [(r, u) for r, u in surviving if power(r, 4) == power(u, 4)]
    assert (sum(map(len, large.values())), len(pairs), len(surviving), len(equal)) == (
        286, 752, 27, 25)
    assert all(r == u for r, u in equal)
    print('Large axes: 286 sets, 752 pairs, 27 after matching, 25 after fourth moments.')
    return equal


def recover(residual, sites, n=9):
    h, k, j, l = residual
    if n == 0:
        if h == k == j == l == 0:
            yield ()
        return
    if len(sites) < n:
        return
    v = sites[0]
    if not (0 <= k <= n*v*v and 0 <= l <= k*v*v):
        return
    yield from recover(residual, sites[1:], n)
    remaining = (h-v, k-v*v, j-v**3, l-v**4)
    for tail in recover(remaining, sites[1:], n-1):
        yield tuple(sorted((v,) + tail))


def integer_roots(Q, J, nu, h):
    a, b, c = COEFFICIENTS[nu][:3]
    z = 4*h*h
    B = 42280*Q - b*z
    C = a*z*z - c*z*Q + 43806*Q*Q - 367500*J
    D = B*B + 1100*C
    if D < 0 or isqrt(D)**2 != D:
        return
    for numerator in {B+isqrt(D), B-isqrt(D)}:
        W, rem = divmod(numerator, 550)
        if W >= 0 and rem == 0:
            yield W


def endpoint_test(moments):
    matched = set()
    for b in range(1, 30):
        band = {j*sign for j in range(b, b+9, 2) for sign in (-1, 1)}
        for v in (-b, -b-8):
            vec = tuple(power(band-{v}, i) for i in range(1, 5))
            if vec in moments:
                assert moments[vec] == [tuple(sorted(band-{v}))]
                matched.add((b, v))
    assert matched == {(b, -b) for b in range(1, 10)} | {(b, -b-8) for b in range(2, 12)}


def minor_axes(pairs):
    roots = 0
    moments = {}
    shapes = set()
    modes = Counter()
    for r, u in pairs:
        Q, J = power(r), power(r, 4)
        for nu, h in product((0, 1), range(334)):
            for W in integer_roots(Q, J, nu, h):
                roots += 1
                if (h+r[0]) % 2 == 0:
                    continue
                major, second, third, fourth = numerators(nu, Q, W, h)
                assert major == 367500*J
                k, k0 = divmod(second, 140)
                j, j0 = divmod(third, 245)
                l, l0 = divmod(fourth, 1470000)
                if k0 or j0 or l0 or k < 0 or not 0 <= l <= 9*37**4:
                    continue
                modes[nu] += 1
                vec = (h, k, j, l)
                if vec not in moments:
                    sites = sorted((t for t in range(-37, 38) if (h-t) % 2 == 0),
                                   key=abs, reverse=True)
                    moments[vec] = list(recover(vec, sites))
                    assert len(moments[vec]) <= 1
                for y in moments[vec]:
                    for e in (1, -1):
                        shapes.add((r, u, scale(y, e*(2*nu-1)), scale(y, e)))
    assert (roots, modes[0], modes[1], len(moments), len(shapes)) == (76, 29, 2, 30, 57)
    assert [m for m, v in moments.items() if not v] == [(6, 564, 216, 70992)]
    endpoint_test(moments)
    print('Small axes: 76 roots, 31 records, 30 moment vectors, 57 ordered quadruples.')
    return shapes


def force(pairs, a, b):
    edges = {(w-v, w+v) for x, y in pairs for v in x for w in y}
    left, right = defaultdict(set), defaultdict(set)
    for d, s in edges:
        left[d].add(s)
        right[s].add(d)
    I, J = set(), set()
    while True:
        old = len(I) + len(J)
        I.update(d for d in left if len(J | left[d]) > b)
        J.update(s for s in right if len(I | right[s]) > a)
        if old == len(I) + len(J):
            return I, J, edges


def strip(k):
    return {t for t in range(-19, 20) if k < abs(t) <= k+10}


def classify(r, u, x, y):
    d, s, edges = force(((r, u), (x, y)), 9, 11)
    f, g, _ = force(((r, y), (x, u)), 10, 8)
    X, Y, D, S = set(r+x), set(u+y), d | f, s | g
    for k in range(10):
        band = strip(k)
        for c, e in product((k+1, -k-10), (1, -1)):
            if X != band-{c*e} or Y != band-{-c*e}:
                continue
            if not set(scale((*range(-9, 8), 2*c+9), e)) <= D:
                continue
            if not set(range(-8, 9)) <= S:
                continue
            if {(e*8, (2*c+10)*j) for j in (-1, 1)} <= edges:
                return k
    if len(X & Y & set(range(-9, 10))) >= 18 and sum(abs(v) <= 9 for v in [*D, *S]) >= 34:
        return 'short'
    if sum(v % 3 == 0 for v in [*D, *S]) >= 34:
        return 'multiples'
    raise AssertionError('Unclassified input')


def sign(v):
    return 1 if v > 0 else -1


def centres():
    cases = 0
    K = set(range(-16, 17, 2))
    for k in range(2, 9):
        for c, tau, e, sigma in product((k+1, -k-10), (0, 1), (-1, 1), (-1, 1)):
            A = 2*k+20 + tau*sign(c)
            B, L = A-18, 2*A-18
            Z = {v*j for v in range(B, A+1, 2) for j in (-1, 1)}
            X = {sigma*e*(2*v-tau) for v in strip(k)-{c}}
            Y = {e*(2*v+tau) for v in strip(k)-{-c}}
            (m,), (n,) = Z-X, Z-Y
            assert X == Z-{m} and Y == Z-{n} and abs(m) == abs(n) in (A, B)

            D = {e*(2*v+2*tau) for v in [*range(-9, 8), 2*c+9]}
            S = {e*(2*v) for v in range(-8, 9)}
            if tau:
                S.update((4*c+20, -4*c-20))
            else:
                D.add(e*16)
            assert K <= D and K <= S
            # The doubled sums contain eight entries congruent to 2 mod 4.
            # The shifted differences contain ten entries divisible by four.
            assert sum(v % 4 == 2 for v in S) == 8
            if tau:
                assert sum(v % 4 == 0 for v in D) == 10
            if sigma < 0:
                D, S = S, D
            if sign(m) != sign(n):
                D, S = S, D
            D, S = set(scale(D-K, sign(n))), set(scale(S-K, sign(n)))
            if tau:
                assert D == {L, -L} and S == {-L}
            else:
                assert D == set() and S == {-L, -18 if abs(n) == A else 18}
            cases += 1
    assert cases == 112
    print('Verified all 112 choices of endpoints, shifts and signs.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use standard Python mode to keep assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--algebra', action='store_true', help='also verify the polynomial identities')
    if parser.parse_args().algebra:
        algebra()
    counts = Counter(classify(*quad) for quad in minor_axes(major_axes()))
    assert counts == {**{k: 4 for k in range(9)}, 9: 2, 'short': 3, 'multiples': 16}
    print('Verified 38 strip cases, 3 short cases and 16 cases modulo three.')
    centres()

