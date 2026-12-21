"""Independent exact-rational certificate checker for generated RH CERT4 boxes.

Uses Taylor remainder enclosures for logarithm, pi, sine, cosine; rational
enclosures for integer bases to rational negative powers; and a global
Lipschitz bound to turn 11x11 per-box point enclosures into continuous bounds.
This is a mathematical diagnostic, not a Lean kernel check.
"""

from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
import re
import sys


FABRIC = Path(sys.argv[1])
ADAPTIVE = len(sys.argv)>2 and sys.argv[2] == 'adaptive'
STEPS = int(sys.argv[2]) if len(sys.argv)>2 and not ADAPTIVE else 10
assert STEPS >= 0
STEPS_T = int(sys.argv[3]) if len(sys.argv)>3 and not ADAPTIVE else STEPS
assert STEPS_T >= 0 and (STEPS_T == 0) == (STEPS == 0)
# The following fixed map is independently selected from exact-fraction
# successful checks. Every unlisted box uses a *single center point*.
GRID_SHAPES = {
    (1,2): '0_0 0_1 0_2 0_3 1_0 1_1 1_2 1_3 1_4 2_0 2_2 2_4 2_6 4_1 5_0 5_1 5_2 5_3 6_0 6_1 25_2',
    (2,2): '7_0 8_0 9_0 10_0 11_0 12_0 13_0 14_0 15_0 16_0 17_0 18_0 25_1',
    (2,4): '19_0 21_0',
    (3,3): '20_0 22_0 23_0',
    (2,3): '24_0',
    (1,3): '25_0 25_3',
    (4,1): '26_0 27_0 28_0 29_0',
    (3,1): '30_0 31_0',
    (2,1): '31_1 32_0 32_2',
}
ADAPTIVE_SHAPES = {name: shape for shape, names in GRID_SHAPES.items() for name in names.split()}
assert len(ADAPTIVE_SHAPES) == 51
NUM = re.compile(r"theorem rcbox_(\d+)_(\d+)\s*:\s*CERT4\s+(\d+)\s+" + r"\((-?[\d/]+)\)\s*" * 7)
PREC = 10**9


def floor_grid(q, scale=10**10):
    return Q(q.numerator*scale//q.denominator,scale)


def ceil_grid(q, scale=10**10):
    return -floor_grid(-q,scale)


def isum(x, y):
    return (x[0]+y[0], x[1]+y[1])


def imul(x, y):
    v = [x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]]
    return min(v), max(v)


@lru_cache(None)
def rho_bounds(n, sigma):
    """Proven integer-exponent rational bounds for n^(-sigma)."""
    if n == 1:
        return Q(1), Q(1)
    assert sigma >= 0
    p, q = sigma.numerator, sigma.denominator
    target = PREC**q
    np = n**p
    lo, hi = 0, PREC
    while lo < hi:
        mid = (lo+hi)//2
        if mid**q*np >= target:
            hi = mid
        else:
            lo = mid+1
    upper = Q(lo, PREC)
    if lo == 0:
        return Q(0), upper
    return Q(lo-1, PREC), upper


@lru_cache(None)
def log_bounds(n):
    if n == 1:
        return Q(0), Q(0)
    x = Q(n-1, n+1)
    total = Q(0)
    K = 90
    for j in range(K):
        total += 2*x**(2*j+1)/(2*j+1)
    tail = 2*x**(2*K+1)/((2*K+1)*(1-x*x))
    return total, total+tail


def atan_bounds(x, K=32):
    total = sum(((-1)**j)*x**(2*j+1)/(2*j+1) for j in range(K))
    tail = x**(2*K+1)/(2*K+1)
    return (total, total+tail) if K%2 == 0 else (total-tail, total)


def pi_bounds():
    a = atan_bounds(Q(1, 5))
    b = atan_bounds(Q(1, 239))
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]


PILO, PIHI = pi_bounds()


def sincos_at(x):
    """Rigorous Taylor enclosures at rational x; assumes |x| <= 4."""
    assert abs(x) <= 4
    N = 17
    sin_v = sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(N))
    cos_v = sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(N))
    sin_e = abs(x)**(2*N+1)/factorial(2*N+1)
    cos_e = abs(x)**(2*N)/factorial(2*N)
    return (sin_v-sin_e, sin_v+sin_e), (cos_v-cos_e, cos_v+cos_e)


@lru_cache(None)
def sincos_bounds(n, t):
    if n == 1 or t == 0:
        return (Q(0),Q(0)), (Q(1),Q(1))
    llo, lhi = log_bounds(n)
    lo, hi = floor_grid(t*llo), ceil_grid(t*lhi)
    # Exact rational nearest-rotation selection; this is not an acceptance
    # test and works with rational pi bounds, without any float operation.
    k = round(((lo+hi)/2)/(PILO+PIHI))
    assert k >= 0
    rlo, rhi = lo-2*k*ceil_grid(PIHI), hi-2*k*floor_grid(PILO)
    assert rlo >= -4 and rhi <= 4
    mid = (rlo+rhi)/2
    radius = (rhi-rlo)/2
    si, co = sincos_at(mid)
    # Both sine and cosine are 1-Lipschitz.
    return (floor_grid(si[0]-radius),ceil_grid(si[1]+radius)), (floor_grid(co[0]-radius),ceil_grid(co[1]+radius))


def projection_lb(m, alpha, beta, sigma, t):
    total = (Q(0),Q(0))
    nlast = m+1
    for n in range(1,nlast+1):
        if n != nlast:
            u, v = sigma-1, t
        else:
            u = nlast+(sigma-1)/2+(sigma*sigma-sigma-t*t)/(12*nlast)
            v = t/2+(2*sigma*t-t)/(12*nlast)
        A = alpha*u+beta*v
        B = alpha*v-beta*u
        si, co = sincos_bounds(n,t)
        z = isum(imul(co,(A,A)), imul(si,(B,B)))
        total = isum(total, imul(rho_bounds(n,sigma), z))
    return total[0]


def sqrt_upper(q, scale=10**9):
    """Smallest k/scale with (k/scale)^2 >= q (all exact integers)."""
    assert q >= 0
    from math import isqrt
    p = q.numerator*scale*scale
    d = q.denominator
    # isqrt of floor(p/d), then round up if needed.
    k = isqrt(p//d)
    if k*k*d < p:
        k += 1
    return Q(k,scale)


def derivative_bound(m, a,b,t1):
    """Rational upper bound on |d/ds ((s-1) EM4_main(s))|.

    Uses certified rational upper enclosures on n^(-a) and log n,
    plus |s|<=b+t1 and |s-1|<=1-a+t1.
    """
    assert m+1 <= 6
    sm = b+t1
    sm1 = 1-a+t1
    n = m+1
    first=sum((rho_bounds(k,a)[1]*(1+sm1*log_bounds(k)[1]) for k in range(1,m+1)),Q(0))
    last=rho_bounds(n,a)[1]*(Q(1,2)+(2*sm+1)/(12*n)+log_bounds(n)[1]*(n+sm1/2+sm*sm1/(12*n)))
    return first+last


found=[]
total_points=0
for source in FABRIC.glob('rc_bx_*.lean'):
    for match in NUM.finditer(source.read_text(encoding='utf-8')):
        band, cell, m=map(int, match.group(1,2,3))
        alpha,beta,ell,a,b,t0,t1=[Q(z) for z in match.group(4,5,6,7,8,9,10)]
        assert alpha*alpha+beta*beta <= 1 and ell>0
        assert Q(0)<=a<=b<=1 and 0<=t0<=t1
        nx,ny=ADAPTIVE_SHAPES.get(f'{band}_{cell}',(0,0)) if ADAPTIVE else (STEPS,STEPS_T)
        L=derivative_bound(m,a,b,t1)
        delta=sqrt_upper((b-a)**2/(nx**2 if nx else 1)
                         +(t1-t0)**2/(ny**2 if ny else 1))/2
        worst=None
        coords=[(a+(b-a)*ix/nx,t0+(t1-t0)*iy/ny)
                for ix in range(nx+1) for iy in range(ny+1)] if nx else [((a+b)/2,(t0+t1)/2)]
        total_points+=len(coords)
        for sigma,t in coords:
                lb=projection_lb(m,alpha,beta,sigma,t)
                if worst is None or lb<worst:
                    worst=lb
        margin=worst-ell-L*delta
        found.append((band,cell,margin,float(margin)))
        if margin<=0:
            print('FAILED',band,cell,'margin',float(margin),flush=True)
        if len(found)%20==0:
            print('CHECKED',len(found),'worst margin',round(min(x[3] for x in found),6),flush=True)

found.sort()
print('GRID_MODE','ADAPTIVE' if ADAPTIVE else f'{STEPS}x{STEPS_T}',
      'TOTAL_GRID_POINTS',total_points)
print('RESULT',len(found),'FAIL',[(b,c,round(v,8)) for b,c,m,v in found if m<=0])
print('WORST',sorted((round(v,9),b,c) for b,c,m,v in found)[:20])
print('CACHE rho',rho_bounds.cache_info(),'trig',sincos_bounds.cache_info(),flush=True)
