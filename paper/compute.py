"""Exact carry moments, finite counts and a sampled Fourier diagnostic."""

# Standard Library
import cmath
from collections import Counter
from fractions import Fraction as Q
from math import isqrt, pi, prod

# First Party
from ouropen_emit import Emitter

BASE = 10  # input_param: decimal notation
DIRECT = 6  # input_param: exhaustive search cutoff
LIMIT = 12  # input_param: maximum split length
GRID = 80  # input_param: subintervals per positive coordinate ray
TERMS = 40  # input_param: even truncation of each arctangent
DIGITS = range(BASE)
COORDS = range(BASE - 1)


def listed_program():
    hits = []
    for k in range(1, 7):
        lo = 10**(k - 1)
        row = [n for n in range(lo, 5*lo)
               if sorted(str(n)) ==
               sorted(str(2*n))]
        hits.append(row)
    return hits


def step(a, d):
    y = (2 * d + a) % BASE
    return tuple((i == y) - (i == d) for i in COORDS)


def moment(pairs):
    return [[Q(sum(x[i] * y[j] for x, y in pairs), len(pairs))
             for j in COORDS] for i in COORDS]


def covariance(out):
    steps = {(a, d): step(a, d) for a in range(2) for d in DIGITS}
    out.check('centered', all(sum(col) == 0 for col in zip(*steps.values())))
    same = moment([(x, x) for x in steps.values()])
    lag = moment([(x, steps[d // 5, e]) for (_, d), x in steps.items()
                  for e in DIGITS])
    sigma = [[same[i][j] + lag[i][j] + lag[j][i] for j in COORDS]
             for i in COORDS]
    for name, matrix in [('gamma0', same), ('gamma1', lag), ('sigma', sigma)]:
        for i, row in enumerate(matrix):
            out.emit(f'{name}.{i}', ' '.join(map(str, row)), auxiliary=True)
    out.check('symmetric', sigma == list(map(list, zip(*sigma))))
    work = [row[:] for row in sigma]
    pivots = []
    for j in COORDS:
        p = work[j][j]
        out.check(f'positive_pivot.{j}', p > 0)
        pivots.append(p)
        out.emit(f'pivot.{j}', p)
        for i in range(j + 1, len(work)):
            for h in range(j + 1, len(work)):
                work[i][h] -= work[i][j] * work[j][h] / p
    out.check('full_rank', len(pivots) == len(COORDS))
    det = prod(pivots)
    out.emit('num', det.numerator)
    out.emit('den', det.denominator, fmt='d')
    out.emit('entry', sigma[0][0])
    out.emit('off', sigma[0][1])
    return det, sigma[0][0]


def atan_bounds(q):
    x = Q(1, q)
    s = sum((-1)**j * x**(2*j + 1) / (2*j + 1) for j in range(TERMS))
    return s, s + x**(2*TERMS + 1) / (2*TERMS + 1)


def constant(out, det):
    t = Q(1, 5)
    for _ in range(2):
        t = 2 * t / (1 - t*t)
    q = (t + 1) / (t - 1)
    out.emit('machin', q)
    a, b = atan_bounds(5)
    c, d = atan_bounds(q)
    low, high = 4 * (4*a - d), 4 * (4*b - c)
    places = 8  # input_param: printed precision for pi
    m = int(low * BASE**places)
    pl, pu = Q(m, BASE**places), Q(m + 1, BASE**places)
    out.check('pi_interval', pl < low < high < pu)
    out.emit('piLow', fixed(m, places))
    out.emit('piHigh', fixed(m + 1, places))
    out.emit('terms', TERMS, note='input_param: even partial sum length')

    def square(x):
        return Q(2, 5)**2 / (det * (2*x)**len(COORDS))

    scale = BASE**TERMS
    n = isqrt(int(square(high) * scale**2))
    out.check('constant_interval', Q(n, scale)**2 < square(high)
              < square(low) < Q(n + 1, scale)**2)
    out.emit('constant', fixed(n, TERMS), auxiliary=True)
    r = n // BASE**(TERMS - 5)
    out.check('outward', Q(r, BASE**5)**2 < square(pu)
              < square(pl) < Q(r + 1, BASE**5)**2)
    out.emit('lower', fixed(r, 5))
    out.emit('upper', fixed(r + 1, 5))


def fixed(integer, places):
    scale = BASE**places
    return f'{integer // scale}.{integer % scale:0{places}d}'


def count_lengths(out):
    # Balanced positional encoding is injective for |coordinate| <= LIMIT.
    unit = [(2 * LIMIT + 1)**i for i in COORDS] + [0]
    move = [[unit[(2*d + a) % BASE] - unit[d] for d in DIGITS]
            for a in range(2)]
    left = [Counter({0: 1}), Counter()]
    right = [Counter(-move[a][d] for d in range(1, 5)) for a in range(2)]
    counts = []
    for k in range(1, LIMIT + 1):
        if k % 2 == 0:
            new = [Counter(), Counter()]
            for a, row in enumerate(left):
                for d in DIGITS:
                    dest, shift = new[d // 5], move[a][d]
                    for x, n in row.items():
                        dest[x + shift] += n
            left = new
        elif k > 1:
            new = [Counter(), Counter()]
            for a, dest in enumerate(new):
                for d in DIGITS:
                    shift = move[a][d]
                    for x, n in right[d // 5].items():
                        dest[x - shift] += n
            right = new
        total = sum(n * right[a].get(x, 0) for a, row in enumerate(left)
                    for x, n in row.items())
        counts.append(total)
        out.emit(f'count.{k}', total, auxiliary=k not in (1, 6, 7, LIMIT))
        out.emit(f'scaled.{k}', f'{total * k**(len(COORDS)/2) / BASE**k:.9f}',
                 auxiliary=True)
    rows = listed_program()
    out.check('exhaustive', list(map(len, rows)) == counts[:DIRECT])
    first = rows[-1][0]
    cyclic = (BASE**DIRECT - 1) // 7
    out.check('examples', first != cyclic and cyclic in rows[-1])
    for key, n in [('first', first), ('cyclic', cyclic)]:
        out.emit(key, n, fmt='d')
        out.emit(key + 'Double', 2*n, fmt='d')
    out.emit('cutoff', LIMIT, note='input_param: last length')
    # Compare the squared scaled counts before rounding either value.
    squares = [Q(n*n * k**len(COORDS), BASE**(2*k))
               for k, n in enumerate(counts, 1)]
    out.check('scaled_turn', squares[-3] < squares[-2] > squares[-1])
    out.check('count_growth', counts[-1] > counts[-2] > 0)
    for name, square in zip(('before', 'after'), squares[-2:]):
        out.emit(name, fixed(rounded_root(square, 4), 4))


def rounded_root(square, places):
    scaled = square * BASE ** (2 * places)
    n = isqrt(int(scaled))
    return n + (4 * scaled >= (2 * n + 1) ** 2)


def ray_endpoint(out, j):
    # Each entry of BASE*M is a Laurent polynomial with powers -1, 0, 1.
    matrix = []
    for a in range(2):
        for b in range(2):
            powers = Counter(step(a, d)[j] for d in DIGITS if d // 5 == b)
            gain = int(a == j % 2)
            loss = int(b == j // 5)
            overlap = int(gain and loss and j == 0)
            expected = Counter(
                {
                    1: gain - overlap,
                    -1: loss - overlap,
                    0: 5 - gain - loss + 2 * overlap,
                }
            )
            out.check(f'phases.{j}.{a}.{b}', powers == expected)
            matrix.append(powers[0] - powers[1] - powers[-1])
    a, b, c, d = matrix
    half = (a + d) // 2
    rad = half**2 - (a * d - b * c)
    out.check(f'real_roots.{j}', a + d == 2 * half and half > 0 and rad > 0)
    return half, rad


def profiles(out):
    groups = {}
    for j in COORDS:
        groups.setdefault(ray_endpoint(out, j), []).append(j)
    expected = [('top', (5, 3**2), [0]),
                ('middle', (3, 3**2 + 4), [2, 4, 5, 7]),
                ('bottom', (3, 3**2 - 4), [1, 3, 6, 8])]
    out.check('profile_classes',
              groups == {key: js for _, key, js in expected})
    for name, (half, rad), _ in expected:
        digits = groups[half, rad]
        out.emit(name + 'Digits', ','.join(map(str, digits)))
        if isqrt(rad) ** 2 == rad:
            out.emit(name, fixed(half + isqrt(rad), 1))
        else:
            formula = rf'({half}+\sqrt{{{rad}}})/{BASE}'
            out.emit(name, formula)
            rounded = half * BASE**3 + rounded_root(Q(rad), 3)
            out.emit(name + 'Approx', fixed(rounded, 4))


def radius(j, u):
    z = [cmath.exp(1j * pi * u * (d == j)) for d in DIGITS]
    a, b, c, d = [sum(z[(2*x + s) % BASE] / z[x] for x in DIGITS
                      if x // 5 == h) / BASE for s in range(2)
                  for h in range(2)]
    root = cmath.sqrt((a - d)**2 + 4*b*c)
    return max(abs(a + d + root), abs(a + d - root)) / 2


def diagnostic(out, variance):
    out.emit('intervals', GRID, note='input_param: mesh per coordinate')
    samples = []
    for i in range(GRID + 1):
        values = [radius(j, i / GRID) for j in COORDS]
        samples.extend((x, i, j) for j, x in enumerate(values))
        out.emit(f'radii.{i}', ' '.join(f'{x:.9f}' for x in values),
                 auxiliary=True)
    peak, index, digit = max(row for row in samples if row[1])
    out.check('sampled_decay', samples[0][0] == 1 and peak < 1)
    out.check('peak_location', (index, digit) == (1, 0))
    approx = 1 - variance * (pi / GRID)**2 / 2
    out.emit('peak', f'{peak:.6f}')
    out.emit('quadratic', f'{approx:.7f}')


def main():
    out = Emitter()
    det, variance = covariance(out)
    constant(out, det)
    count_lengths(out)
    profiles(out)
    diagnostic(out, variance)
    out.save()


if __name__ == '__main__':
    main()
