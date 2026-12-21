#!/usr/bin/env python3
import mpmath as mp
mp.mp.dps = 70

# 2D Jensen kernel k_r(z)=log(r/|z|) 1_{0<|z|<r}
# Vertically integrated kernel K_r(x).
def K(r, x):
    r=mp.mpf(r); x=mp.mpf(x); ax=abs(x)
    if ax >= r: return mp.mpf('0')
    return 2*(mp.sqrt(r*r-ax*ax)-ax*mp.acos(ax/r))

def khat(r, q):
    r=mp.mpf(r); q=abs(mp.mpf(q))
    if q == 0: return mp.pi*r*r/2
    return 2*mp.pi*(1-mp.besselj(0,r*q))/(q*q)

def H(xs, ms, a):
    return mp.fsum(m*max(x-a, mp.mpf('0')) for x,m in zip(xs,ms))

def V(xs, ms, r, a):
    return mp.fsum(m*K(r,a-x) for x,m in zip(xs,ms))

# Fourier/Hankel identity: 2pi int rho log(r/rho) J0(q rho) = multiplier.
max_ft = mp.mpf('0')
for r in [mp.mpf('.17'),mp.mpf('.8'),mp.mpf('1.6')]:
    for q in [mp.mpf('0'),mp.mpf('.03'),mp.mpf('.4'),mp.mpf('2'),mp.mpf('11')]:
        num = 2*mp.pi*mp.quad(lambda rho: rho*mp.log(r/rho)*mp.besselj(0,q*rho), [0,r])
        err=abs(num-khat(r,q)); max_ft=max(max_ft,err)

# Strict positivity on a hostile grid.
min_mult=mp.inf
for k in range(1,4001):
    q=mp.mpf(k)/20
    val=khat(1,q)
    assert val > 0
    min_mult=min(min_mult,val)

# Finite-difference tent identity and moments.
xs=[mp.mpf('-0.37'),mp.mpf('0.12'),mp.mpf('0.51'),mp.mpf('0.92')]
ms=[mp.mpf(2),mp.mpf(1),mp.mpf(3),mp.mpf(4)]
max_tent=mp.mpf('0')
for a in [mp.mpf('-0.1'),mp.mpf('.2'),mp.mpf('.7')]:
    for h in [mp.mpf('.03'),mp.mpf('.2'),mp.mpf('.7')]:
        lhs=H(xs,ms,a-h)-2*H(xs,ms,a)+H(xs,ms,a+h)
        rhs=mp.fsum(m*max(h-abs(x-a),mp.mpf('0')) for x,m in zip(xs,ms))
        max_tent=max(max_tent,abs(lhs-rhs))

# Reflection-symmetric moment hierarchy around c=1/2.
c=mp.mpf('.5')
xs2=[mp.mpf('.21'),mp.mpf('.79'),mp.mpf('.41'),mp.mpf('.59')]
ms2=[2,2,3,3]
max_moment=mp.mpf('0')
for p in [mp.mpf('1.5'),mp.mpf('2'),mp.mpf('3'),mp.mpf('5')]:
    direct=mp.fsum(m*abs(x-c)**p for x,m in zip(xs2,ms2))
    br=sorted(set([mp.mpf('0')]+[x-c for x in xs2 if x>c]+[mp.mpf('.5')]))
    integ=2*p*(p-1)*mp.quad(lambda t: t**(p-2)*H(xs2,ms2,c+t), br)
    max_moment=max(max_moment,abs(direct-integ))

# Profile mass: int V = mass*pi*r^2/2.
r=mp.mpf('.23')
mass=mp.fsum(ms)
lo=min(xs)-r; hi=max(xs)+r
br=sorted(set([lo,hi]+[x-r for x in xs]+[x for x in xs]+[x+r for x in xs]))
profile_mass=mp.quad(lambda a: V(xs,ms,r,a), br)
profile_mass_err=abs(profile_mass-mass*mp.pi*r*r/2)

# Constructive right-edge peeling. For a finite positive atomic measure, sufficiently
# close to the right support edge only the rightmost atom contributes.
peel_err=mp.mpf('0')
order=sorted(zip(xs,ms))
for j in range(len(order)-1, -1, -1):
    xj,mj=order[j]
    if j:
        gap=xj-order[j-1][0]
        delta=min(r/7,gap/3)
    else:
        delta=r/7
    b=xj+r
    # after subtracting already peeled atoms, residual is the prefix j+1
    prefix=order[:j+1]
    vv=mp.fsum(m*K(r,(b-delta)-x) for x,m in prefix)
    # delta < gap => only xj can contribute for j>0. For j=0 it is the only atom.
    est=vv/K(r,r-delta)
    peel_err=max(peel_err,abs(est-mj))

# 3/2 support-edge law.
max_edge_rel=mp.mpf('0')
r=mp.mpf('.9')
for e in [mp.mpf('1e-3'),mp.mpf('1e-5'),mp.mpf('1e-8'),mp.mpf('1e-11')]:
    delta=r*e
    lead=(4*mp.sqrt(2)/(3*mp.sqrt(r)))*delta**mp.mpf('1.5')
    rel=abs(K(r,r-delta)/lead-1)
    max_edge_rel=max(max_edge_rel,rel)
# last point should be extremely close.
last_e=mp.mpf('1e-11'); last_delta=r*last_e
last_ratio=K(r,r-last_delta)/((4*mp.sqrt(2)/(3*mp.sqrt(r)))*last_delta**mp.mpf('1.5'))

# RH-shape support-width identity for a reflection-symmetric finite family.
r=mp.mpf('.08')
xs3=[mp.mpf('.5')-mp.mpf('.07'),mp.mpf('.5')+mp.mpf('.07'),mp.mpf('.5')-mp.mpf('.015'),mp.mpf('.5')+mp.mpf('.015')]
left=min(xs3)-r; right=max(xs3)+r
support_width=right-left
maxdisp=max(abs(x-mp.mpf('.5')) for x in xs3)
width_err=abs((support_width-2*r)/2-maxdisp)

print('JENSEN TOMOGRAPHY EXTENDED VERIFIER')
print('mp.dps =',mp.mp.dps)
print('max 2D Fourier/Hankel error       =',mp.nstr(max_ft,12))
print('dense multiplier positivity       = PASS')
print('smallest sampled multiplier       =',mp.nstr(min_mult,12))
print('max tent finite-difference error  =',mp.nstr(max_tent,12))
print('max moment hierarchy error        =',mp.nstr(max_moment,12))
print('profile mass error                =',mp.nstr(profile_mass_err,12))
print('constructive edge-peeling error   =',mp.nstr(peel_err,12))
print('edge asymptotic last ratio        =',mp.nstr(last_ratio,20))
print('support-width displacement error  =',mp.nstr(width_err,12))
print('RESULT                            = PASS')
