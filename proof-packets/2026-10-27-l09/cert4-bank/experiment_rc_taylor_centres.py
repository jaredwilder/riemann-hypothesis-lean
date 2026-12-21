"""Experimental independent-of-grid *second-order* single-centre test.

Exact arithmetic, using the frozen point enclosures and a global analytic
Hessian bound. For each CERT4 box prove

 P(s) >= P(c) - (width/2)|P_sigma(c)| - (height/2)|P_t(c)|
                  - (H/8)*(width^2+height^2)

for one rational centre c, with H >= max |F''_M| throughout the box.
Only attempts a one-point proof, and reports every fail. Research extension,
not a Lean-kernel checker.
"""

from fractions import Fraction as Q
from pathlib import Path
import cmath
import contextlib
import io
import math
import runpy
import sys


BASE=Path(sys.argv[1]).resolve()
orig_argv=sys.argv
try:
    sys.argv=[str(Path(__file__).with_name("certify_rc_grid.py")),str(BASE),"adaptive"]
    with contextlib.redirect_stdout(io.StringIO()):
        cc=runpy.run_path(sys.argv[0])
finally:
    sys.argv=orig_argv

NUM=cc["NUM"]
lb=cc["projection_lb"]
rho=cc["rho_bounds"]
lg=cc["log_bounds"]
sincos=cc["sincos_bounds"]
imul=cc["imul"]
isum=cc["isum"]


def neg(x): return -x[1],-x[0]
def sub(x,y): return isum(x,neg(y))
def sc(x,r): return imul(x,(r,r))
def absmax(x): return max(abs(x[0]),abs(x[1]))


def derivative_components(m,sigma,t):
    """Rational enclosures of real/imaginary F_M'(sigma+i*t)."""
    real=(Q(0),Q(0)); imag=(Q(0),Q(0))
    for n in range(1,m+2):
        l=lg(n)
        if n<=m:
            A=sub((Q(1),Q(1)),sc(l,sigma-1))
            B=sc(l,-t)
        else:
            u=n+(sigma-1)/2+(sigma*sigma-sigma-t*t)/(12*n)
            v=t/2+(2*sigma*t-t)/(12*n)
            A=sub((Q(1,2)+(2*sigma-1)/(12*n),)*2,sc(l,u))
            B=sub((t/(6*n),)*2,sc(l,v))
        si,co=sincos(n,t)
        ur=isum(imul(A,co),imul(B,si))
        ui=sub(imul(B,co),imul(A,si))
        real=isum(real,imul(rho(n,sigma),ur))
        imag=isum(imag,imul(rho(n,sigma),ui))
    return real,imag


def second_derivative_bound(m,a,b,t1):
    S=b+t1
    V=1-a+t1
    val=Q(0)
    for k in range(1,m+1):
        l=lg(k)[1]
        val+=rho(k,a)[1]*(V*l*l+2*l)
    n=m+1
    l=lg(n)[1]
    B=n+V/2+S*V/(12*n)
    Bp=Q(1,2)+(2*S+1)/(12*n)
    val+=rho(n,a)[1]*(Q(1,6*n)+2*l*Bp+l*l*B)
    return val


results=[]
numeric_diagnostic_fail=[]
for source in sorted(BASE.glob('rc_bx_*.lean')):
    for match in NUM.finditer(source.read_text(encoding='utf8')):
        band,cell,m=map(int,match.group(1,2,3))
        alpha,beta,ell,a,b,t0,t1=[Q(match.group(i)) for i in range(4,11)]
        assert alpha*alpha+beta*beta<=1 and ell>0
        assert 0<=a<=b<=1 and 0<=t0<=t1 and m+1<=6
        sigma=(a+b)/2; t=(t0+t1)/2
        R,I=derivative_components(m,sigma,t)
        gx=isum(sc(R,alpha),sc(I,beta))
        gy=sub(sc(R,beta),sc(I,alpha))
        H=second_derivative_bound(m,a,b,t1)
        margin=lb(m,alpha,beta,sigma,t)-ell-(b-a)*absmax(gx)/2-(t1-t0)*absmax(gy)/2-H*((b-a)**2+(t1-t0)**2)/8
        results.append((band,cell,margin,absmax(gx),absmax(gy),H))
        # Floating point is a *non-decisional sanity control only*: check an
        # independently evaluated complex derivative falls inside the exact
        # rational intervals, and the exact Hessian bound dominates |F''|.
        s=complex(float(sigma),float(t))
        d=0j
        dd=0j
        for k in range(1,m+1):
            logk=math.log(k)
            atom=cmath.exp(-s*logk)
            d+=atom*(1-(s-1)*logk)
            dd+=atom*((s-1)*logk**2-2*logk)
        n=m+1
        logn=math.log(n)
        B=n+(s-1)/2+s*(s-1)/(12*n)
        Bp=0.5+(2*s-1)/(12*n)
        atom=cmath.exp(-s*logn)
        d+=atom*(Bp-logn*B)
        dd+=atom*(1/(6*n)-2*logn*Bp+logn**2*B)
        tol=1e-7
        if not (float(R[0])-tol<=d.real<=float(R[1])+tol
                and float(I[0])-tol<=d.imag<=float(I[1])+tol
                and abs(dd)<=float(H)+tol):
            numeric_diagnostic_fail.append((band,cell))

assert len(results)==136 and len({(b,c) for b,c,*_ in results})==136
passes=[r for r in results if r[2]>0]
fails=[r for r in results if r[2]<=0]
print('TAYLOR_ONE_CENTRE_PASS',len(passes),'OF',len(results))
print('UNIFORM_RATIONAL_SLACK_GT_2_5',all(r[2]>Q(2,5) for r in results))
print('NUMERICAL_DERIVATIVE_SANITY_FAIL',numeric_diagnostic_fail)
print('NEGATIVE_MARGINS',[(a,b,round(float(q),7)) for a,b,q,*_ in sorted(fails,key=lambda x:x[2])[:30]])
print('TIGHTEST_POSITIVE',[(a,b,round(float(q),7)) for a,b,q,*_ in sorted(passes,key=lambda x:x[2])[:15]])
if '--list' in sys.argv[2:]:
    print('BEGIN_EXACT_MARGIN_FLOORS_MICRO')
    print('band\tcell\tlower_margin_micro')
    for band,cell,margin,*_ in sorted(results):
        assert margin>0
        print(f'{band}\t{cell}\t{int(margin*1_000_000)}')
    print('END_EXACT_MARGIN_FLOORS_MICRO')
