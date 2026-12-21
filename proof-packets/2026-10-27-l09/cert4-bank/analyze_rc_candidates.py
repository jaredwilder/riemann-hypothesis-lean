"""Exploratory sampling of RH CERT4 candidates (NOT formal verification)."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import math
import re
import sys


BASE = Path(sys.argv[1])
PATTERN = re.compile(
    r"theorem rcbox_(\d+)_(\d+)\s*:\s*CERT4\s+(\d+)\s+"
    + r"\((-?[\d/]+)\)\s*" * 7
)


def number(raw):
    return float(Fraction(raw))


def rational_power_upper(n, a, scale=10**12):
    """Exact rational upper enclosure for n**(-a), a nonnegative rational."""
    assert a >= 0
    p, q = a.numerator, a.denominator
    threshold = scale**q
    den = n**p
    low, high = 0, scale
    while low < high:
        mid = (low + high) // 2
        if mid**q * den >= threshold:
            high = mid
        else:
            low = mid + 1
    return Fraction(low, scale)


def values(sigma, t, m, alpha, beta):
    def projection(n, u, v):
        phase = t * math.log(n)
        real = u * math.cos(phase) + v * math.sin(phase)
        imag = v * math.cos(phase) - u * math.sin(phase)
        return n ** (-sigma) * (alpha * real + beta * imag)

    p = sum(projection(n, sigma - 1, t) for n in range(1, m + 1))
    n = m + 1
    u = (sigma - 1) / 2 + n + (sigma * sigma - sigma - t * t) / (12 * n)
    v = t / 2 + (2 * sigma * t - t) / (12 * n)
    p += projection(n, u, v)
    b = n ** (-sigma - 4) + n ** (-sigma - 3) / (sigma + 3)
    prod = math.prod((sigma + j) ** 2 + t * t for j in [0, 1, 2, 3, -1])
    return p, prod * b * b


records = []
direction_fail = []
invalid_intervals = []
grid_lipschitz_fail = []
grid_lipschitz_margin_list = []
coarse_lipschitz_margin_list = []
elementary_lipschitz_margin_list = []
simple_rational_lipschitz_margin_list = []
for path in BASE.glob('rc_bx_*.lean'):
    source = path.read_text(encoding='utf-8')
    for match in PATTERN.finditer(source):
        band, cell, m = map(int, match.group(1, 2, 3))
        exact = [Fraction(v) for v in match.group(4, 5, 6, 7, 8, 9, 10)]
        ealpha, ebeta, eell, ea, eb, et0, et1 = exact
        if ealpha**2 + ebeta**2 > 1:
            direction_fail.append((band, cell))
        if not (eell > 0 and 0 <= ea <= eb <= 1 and 0 <= et0 <= et1):
            invalid_intervals.append((band, cell))
        alpha, beta, ell, a, b, t0, t1 = map(float, exact)
        minp = math.inf
        maxratio = 0.0
        for x in range(11):
            sigma = a + (b - a) * x / 10
            for y in range(11):
                t = t0 + (t1 - t0) * y / 10
                projection, q = values(sigma, t, m, alpha, beta)
                minp = min(minp, projection)
                maxratio = max(maxratio, q / (518400 * ell * ell))
        n = m + 1
        s_max = math.hypot(b, t1)
        sm1_max = math.hypot(1-a, t1)
        # F(s)=(s-1) EM4_main(s), complex analytic. Its derivative
        # controls the projected value for all directions of norm <= 1.
        deriv_bound = sum(k**(-a) * (1 + sm1_max*math.log(k)) for k in range(1, m+1))
        deriv_bound += n**(-a) * (0.5 + (2*s_max+1)/(12*n)
                                       + math.log(n) * (n + sm1_max/2 + s_max*sm1_max/(12*n)))
        dist_grid_max = math.hypot(b-a, t1-t0)/20
        lipschitz_margin = (minp - ell) - deriv_bound * dist_grid_max
        grid_lipschitz_margin_list.append((round(lipschitz_margin, 6), band, cell, round(deriv_bound, 4), round(dist_grid_max, 6)))
        s_coarse = b + t1
        sm1_coarse = 1-a+t1
        deriv_coarse = sum(k**(-a) * (1 + sm1_coarse*math.log(k)) for k in range(1,m+1))
        deriv_coarse += n**(-a)*(0.5+(2*s_coarse+1)/(12*n) + math.log(n)*(n+sm1_coarse/2+s_coarse*sm1_coarse/(12*n)))
        coarse_lipschitz_margin_list.append((round((minp-ell)-deriv_coarse*dist_grid_max,6),band,cell))
        deriv_elem = 1 + (m-1) * (1+sm1_coarse*2) + (0.5+(2*s_coarse+1)/(12*n) + 2*(n+sm1_coarse/2+s_coarse*sm1_coarse/(12*n)))
        elementary_lipschitz_margin_list.append((round((minp-ell)-deriv_elem*dist_grid_max,6),band,cell))
        simple_rational_lipschitz_margin_list.append((round((minp-ell)-deriv_elem*((b-a)+(t1-t0))/20,6),band,cell))
        if lipschitz_margin <= 0:
            grid_lipschitz_fail.append((band, cell, round(lipschitz_margin, 6)))
        cap = math.prod((b + j) ** 2 + t1 * t1 for j in [0, 1, 2, 3])
        cap *= (1 - a) ** 2 + t1 * t1
        cap *= (n ** (-a - 4) + n ** (-a - 3) / (a + 3)) ** 2
        rigorous_form_bound = cap / (518400 * ell * ell)
        ea, eb, et1 = exact[3], exact[4], exact[6]
        eell = exact[2]
        exact_cap = math.prod((eb + j) ** 2 + et1**2 for j in [0, 1, 2, 3])
        exact_cap *= (1 - ea) ** 2 + et1**2
        bupper = rational_power_upper(n, ea) / n**4 * (1 + Fraction(n) / (ea + 3))
        exact_ratio = exact_cap * bupper**2 / (518400 * eell**2)
        records.append((band, cell, m, a, b, t0, t1, ell, minp - ell, maxratio, rigorous_form_bound, exact_ratio, path.name))

records.sort()
print('PARSED', len(records), 'BY_BAND', sorted(Counter(r[0] for r in records).items()))
print('EXACT_RATIONAL_UNIT_DIRECTION_FAIL', direction_fail)
print('EXACT_RATIONAL_INTERVAL_FAIL', invalid_intervals)
print('GRID_COMPLETENESS_LIPSCHITZ_FAIL', len(grid_lipschitz_fail), grid_lipschitz_fail[:100])
print('WORST_GRID_LIPSCHITZ_MARGIN', sorted(grid_lipschitz_margin_list)[:20])
print('WORST_COARSE_GRID_LIPSCHITZ_MARGIN', sorted(coarse_lipschitz_margin_list)[:20])
print('WORST_ELEMENTARY_GRID_LIPSCHITZ_MARGIN', sorted(elementary_lipschitz_margin_list)[:20])
print('WORST_RATIONAL_L1_GRID_LIPSCHITZ_MARGIN', sorted(simple_rational_lipschitz_margin_list)[:20])
print('SAMPLED_PROJECTION_NEGATIVE', [(r[0], r[1], round(r[8], 6)) for r in records if r[8] < -1e-8])
print('SAMPLED_REMAINDER_FAIL', [(r[0], r[1], round(r[9], 6)) for r in records if r[9] >= 1])
print('MONOTONE_REMAINDER_BOUND_FAIL', [(r[0], r[1], round(r[10], 6)) for r in records if r[10] >= 1])
print('EXACT_RATIONAL_REMAINDER_BOUND_FAIL', [(r[0], r[1]) for r in records if r[11] >= 1])
print('WORST_PROJECTION_MARGIN', sorted([(round(r[8], 6), r[0], r[1]) for r in records])[:15])
print('WORST_REMAINDER_RATIO', sorted([(round(r[9], 6), r[0], r[1]) for r in records], reverse=True)[:15])
print('WORST_MONOTONE_BOUND', sorted([(round(r[10], 6), r[0], r[1]) for r in records], reverse=True)[:15])
print('WORST_EXACT_BOUND', sorted([(round(float(r[11]), 9), r[0], r[1]) for r in records], reverse=True)[:15])
for band in range(25, 36):
    subset = [r for r in records if r[0] == band]
    print('BAND', band, 'BOXES', len(subset), 'MIN_PROJ_MARGIN', round(min(r[8] for r in subset), 6), 'MAX_Q_RATIO', round(max(r[9] for r in subset), 6))
