#!/usr/bin/env python3
"""Deterministic hostile checks for the horizontal-zero tomography packet.

This is not a proof engine. It checks constants and identities used in the paper
proofs against random finite weighted zero configurations at high precision.
"""
from __future__ import annotations
import random
import mpmath as mp

mp.mp.dps = 70
rng = random.Random(20260912)

def H(atoms, a):
    return mp.fsum(m * max(mp.mpf('0'), x-a) for x,m in atoms)

def K_closed(r, x):
    ax = abs(x)
    if ax >= r:
        return mp.mpf('0')
    y = mp.sqrt(r*r - ax*ax)
    return 2*(y - ax*mp.acos(ax/r))

def K_integral(r, x):
    ax = abs(x)
    if ax >= r:
        return mp.mpf('0')
    y = mp.sqrt(r*r - ax*ax)
    f = lambda t: mp.log(r/mp.sqrt(x*x+t*t))
    if ax == 0:
        return 2*mp.quad(lambda t: mp.log(r/t), [0, y])
    return mp.quad(f, [-y, 0, y])

def arcsine_bridge_rhs(atoms, r, x0):
    breaks=[-mp.pi/2]
    for x,_ in atoms:
        u=(x-x0)/r
        if -1 < u < 1:
            breaks.append(mp.asin(u))
    breaks=sorted(breaks+[mp.pi/2])
    integral = mp.quad(lambda th: H(atoms, x0 + r*mp.sin(th)), breaks)
    return 2*integral - 2*mp.pi*H(atoms, x0)

def v_direct(atoms, r, x0):
    return mp.fsum(m*K_closed(r, x0-x) for x,m in atoms)

def moment_right(atoms, c, p):
    return mp.fsum(m*(x-c)**p for x,m in atoms if x > c)

def moment_from_H(atoms, c, p):
    xs = [x for x,_ in atoms if x > c]
    if not xs:
        return mp.mpf('0')
    top = max(xs)
    breaks=[c]+sorted(x for x,_ in atoms if c < x < top)+[top]
    val = mp.quad(lambda a: (a-c)**(p-2)*H(atoms,a), breaks)
    return p*(p-1)*val

def assert_close(a,b,tol,label):
    err=abs(a-b)
    scale=max(mp.mpf('1'),abs(a),abs(b))
    if err > tol*scale:
        raise AssertionError(f"{label}: {a} != {b}, err={err}")
    return err

print('HORIZONTAL ZERO TOMOGRAPHY VERIFIER')
print('mp.dps =', mp.mp.dps)
max_moment_err=mp.mpf('0')
max_kernel_err=mp.mpf('0')
max_bridge_err=mp.mpf('0')
max_slope_err=mp.mpf('0')

for trial in range(20):
    xs=sorted({mp.mpf(rng.randint(-90,90))/100 for _ in range(12)})
    while len(xs)<6:
        xs=sorted(set(xs+[mp.mpf(rng.randint(-90,90))/100]))
    atoms=[(x, rng.randint(1,4)) for x in xs[:8]]
    c=mp.mpf('-1.1')
    for p in (2,3,4,5):
        lhs=moment_right(atoms,c,p)
        rhs=moment_from_H(atoms,c,p)
        max_moment_err=max(max_moment_err, assert_close(lhs,rhs,mp.mpf('1e-45'),f'moment p={p}'))
    a=mp.mpf(rng.randint(-70,70))/100 + mp.mpf('0.0037')
    while min(abs(a-x) for x,_ in atoms) < mp.mpf('0.01'):
        a += mp.mpf('0.013')
    eps=min(mp.mpf('1e-8'), min(abs(a-x) for x,_ in atoms)/10)
    deriv=(H(atoms,a+eps)-H(atoms,a))/eps
    expected=-sum(m for x,m in atoms if x>a)
    max_slope_err=max(max_slope_err, assert_close(deriv,mp.mpf(expected),mp.mpf('1e-40'),'right slope'))
    r=mp.mpf('0.61')
    x0=mp.mpf(rng.randint(-40,40))/100 + mp.mpf('0.007')
    for x,_ in atoms[:4]:
        kc=K_closed(r,x0-x)
        ki=K_integral(r,x0-x)
        max_kernel_err=max(max_kernel_err, assert_close(kc,ki,mp.mpf('1e-45'),'kernel'))
    vd=v_direct(atoms,r,x0)
    va=arcsine_bridge_rhs(atoms,r,x0)
    max_bridge_err=max(max_bridge_err, assert_close(vd,va,mp.mpf('1e-40'),'arcsine bridge'))

for r in (mp.mpf('0.13'), mp.mpf('0.5'), mp.mpf('1.7')):
    val=2*mp.pi*mp.quad(lambda rho: rho*mp.log(r/rho), [0,r])
    assert_close(val, mp.pi*r*r/2, mp.mpf('1e-50'), 'planar constant')

def partial_vertical_weight(r, dx, gamma, A, B):
    if abs(dx)>=r:
        return mp.mpf('0')
    y=mp.sqrt(r*r-dx*dx)
    lo=max(A-gamma,-y); hi=min(B-gamma,y)
    if lo>=hi:
        return mp.mpf('0')
    f=lambda t: mp.log(r/mp.sqrt(dx*dx+t*t))
    if lo<0<hi:
        return mp.quad(f,[lo,0,hi])
    return mp.quad(f,[lo,hi])

for trial in range(12):
    r=mp.mpf('0.35'); x0=mp.mpf('0.72'); A=mp.mpf('5'); B=mp.mpf('9')
    pts=[]
    for _ in range(15):
        beta=mp.mpf(rng.randint(20,120))/100
        gamma=mp.mpf(rng.randint(430,970))/100
        mult=rng.randint(1,3)
        pts.append((beta,gamma,mult))
    V=mp.fsum(m*partial_vertical_weight(r,x0-b,g,A,B) for b,g,m in pts)
    lower=mp.fsum(m*K_closed(r,x0-b) for b,g,m in pts if A+r <= g <= B-r)
    upper=mp.fsum(m*K_closed(r,x0-b) for b,g,m in pts if A-r < g < B+r)
    if not (lower <= V + mp.mpf('1e-35') and V <= upper + mp.mpf('1e-35')):
        raise AssertionError((lower,V,upper))

print('max moment identity error       =', mp.nstr(max_moment_err, 8))
print('max one-sided slope error       =', mp.nstr(max_slope_err, 8))
print('max vertical-kernel error       =', mp.nstr(max_kernel_err, 8))
print('max arcsine-bridge error        =', mp.nstr(max_bridge_err, 8))
print('planar Jensen constant checks   = PASS')
print('finite-band tube inequalities   = PASS')
print('RESULT                          = PASS')
