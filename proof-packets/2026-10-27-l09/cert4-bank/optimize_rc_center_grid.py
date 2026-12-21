"""Research extension: exact rational *cell-centred* CERT4 grid search.

Starting from the independently audited `certify_rc_grid.py` arithmetic
enclosures, replace grid vertices by one point at the centre of each cell.
For nx by ny equal-sized cells, all points in the rectangle lie within
  delta = sqrt((b-a)^2/nx^2 + (t1-t0)^2/ny^2)/2
of a sample centre. This is precisely the same delta as the endpoint grid
with (nx+1)*(ny+1) samples, but now requires nx*ny evaluations.

Choose the smallest rectangular *centred* grid among all nx,ny <= LIMIT
whose exact rational margin is positive. This is a heuristic minimum within
the enumerated rectangular designs, not a globally optimal certificate.

The helper methods are imported from the frozen checker by replaying it once.
That replay is suppressed on stdout and does not replace its independent
original checks. Python 3.11+, standard library only.
"""

import contextlib
from collections import Counter
from fractions import Fraction
import io
from pathlib import Path
import runpy
import sys


BASE = Path(sys.argv[1]).resolve()
LIMIT = int(sys.argv[2]) if len(sys.argv) > 2 else 12
assert 1 <= LIMIT <= 40

original_argv = sys.argv
try:
    sys.argv = [str(Path(__file__).with_name("certify_rc_grid.py")), str(BASE), "adaptive"]
    with contextlib.redirect_stdout(io.StringIO()):
        certified = runpy.run_path(sys.argv[0])
finally:
    sys.argv = original_argv

NUM = certified["NUM"]
projection_lb = certified["projection_lb"]
derivative_bound = certified["derivative_bound"]
sqrt_upper = certified["sqrt_upper"]


def centre_grid_margin(m, alpha, beta, ell, a, b, t0, t1, nx, ny):
    """Strict lower bound on min(P)-ell over a whole rational rectangle."""
    L = derivative_bound(m, a, b, t1)
    distance = sqrt_upper((b-a)**2 / nx**2 + (t1-t0)**2 / ny**2) / 2
    minimum = None
    for i in range(nx):
        sigma = a + Fraction(2*i+1, 2*nx)*(b-a)
        for j in range(ny):
            t = t0 + Fraction(2*j+1, 2*ny)*(t1-t0)
            p = projection_lb(m, alpha, beta, sigma, t)
            minimum = p if minimum is None or p < minimum else minimum
    return minimum - ell - L*distance


shapes = sorted(((nx, ny) for nx in range(1, LIMIT+1)
                 for ny in range(1, LIMIT+1)),
                key=lambda v: (v[0]*v[1], abs(v[0]-v[1]), v[0]))
results = []
for src in sorted(BASE.glob("rc_bx_*.lean")):
    for match in NUM.finditer(src.read_text(encoding="utf8")):
        band, cell, m = (int(match.group(i)) for i in (1,2,3))
        alpha, beta, ell, a, b, t0, t1 = (Fraction(match.group(i)) for i in range(4,11))
        assert alpha**2 + beta**2 <= 1 and ell > 0 and a <= b and t0 <= t1
        winner = None
        for nx, ny in shapes:
            margin = centre_grid_margin(m,alpha,beta,ell,a,b,t0,t1,nx,ny)
            if margin > 0:
                winner = (nx,ny,margin)
                break
        if winner is None:
            raise AssertionError(f"no positive centred grid for {band,cell}")
        nx, ny, margin = winner
        results.append((band,cell,nx,ny,margin))
        if len(results)%20 == 0:
            print("CHECKED",len(results),"TOTAL",sum(r[2]*r[3] for r in results),flush=True)

assert len(results) == 136
print("CENTRED_GRID_CANDIDATE_COUNT", len(results))
print("CENTRED_GRID_TOTAL_POINTS", sum(r[2]*r[3] for r in results))
print("SHAPE_DISTRIBUTION", sorted(Counter((r[2],r[3]) for r in results).items()))
print("TIGHTEST",[(b,c,nx,ny,float(m)) for b,c,nx,ny,m in
                 sorted(results,key=lambda r:r[4])[:12]])
print("SHAPE_ASSIGNMENTS")
for nx,ny in sorted({(r[2],r[3]) for r in results}):
    print((nx,ny)," ".join(f"{b}_{c}" for b,c,x,y,m in results if (x,y)==(nx,ny)))
