#!/usr/bin/env python3
"""Exact/symbolic regression checks for the multi-site polynomial heat-flow control."""

import sympy as sp

x, t, a, b = sp.symbols("x t a b", real=True, positive=True)
P0 = (x**2 - a**2)**2 * (x**2 - b**2)**2

# Degree 8 => exp(-t D^2) terminates after D^8.
Pt = sp.expand(sum(((-t)**k / sp.factorial(k)) * sp.diff(P0, x, 2*k) for k in range(5)))

assert sp.expand(Pt.subs(t, 0) - P0) == 0
for r in (a, -a, b, -b):
    assert sp.simplify(P0.subs(x, r)) == 0
    assert sp.simplify(sp.diff(P0, x).subs(x, r)) == 0

# At x=a, writing P0=(x-a)^2 G_a, we should have P0''(a)=2G_a(a).
Ga = sp.cancel(P0 / (x-a)**2)
assert sp.simplify(sp.diff(P0, x, 2).subs(x, a) - 2*Ga.subs(x, a)) == 0
assert sp.factor(Ga.subs(x, a)) == 4*a**2*(a-b)**2*(a+b)**2

# The heat equation holds exactly.
assert sp.expand(sp.diff(Pt, t) + sp.diff(Pt, x, 2)) == 0

# Numerical control: a=1,b=3.  Positive t stays real in the tested samples;
# negative t produces nonreal pairs near both positive collision sites and their negatives.
Q = sp.Poly(Pt.subs({a: 1, b: 3}), x)
for tv in (sp.Rational(1,1000), sp.Rational(1,100), sp.Rational(1,20)):
    roots = sp.nroots(Q.as_expr().subs(t, tv), n=40, maxsteps=200)
    assert max(abs(complex(r).imag) for r in roots) < 1e-25

for tv in (-sp.Rational(1,1000), -sp.Rational(1,100)):
    roots = [complex(r) for r in sp.nroots(Q.as_expr().subs(t, tv), n=40, maxsteps=200)]
    assert sum(abs(r.imag) > 1e-8 for r in roots) == 8

print("PASS exact heat equation")
print("PASS simultaneous double roots at +/-a,+/-b")
print("PASS exact local coefficient P0''(a)=2G_a(a)")
print("PASS numerical positive-time real roots for a=1,b=3")
print("PASS numerical negative-time off-axis splitting for a=1,b=3")
print("NOTE global real-rootedness for all t>0 is supplied by the classical Polya-Benz theorem")
