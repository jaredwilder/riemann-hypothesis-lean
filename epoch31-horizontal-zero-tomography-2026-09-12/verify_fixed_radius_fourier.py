#!/usr/bin/env python3
import mpmath as mp
mp.mp.dps=70

def K(r,x):
    x=mp.mpf(x); r=mp.mpf(r); ax=abs(x)
    if ax>=r: return mp.mpf('0')
    return 2*(mp.sqrt(r*r-ax*ax)-ax*mp.acos(ax/r))

def khat_closed(r,xi):
    r=mp.mpf(r); xi=mp.mpf(xi)
    if xi==0: return mp.pi*r*r/2
    return 2*mp.pi*(1-mp.besselj(0,r*xi))/(xi*xi)

mx=mp.mpf('0')
for r in [mp.mpf('.13'), mp.mpf('.7'), mp.mpf('1.4')]:
    for xi in [mp.mpf('0'),mp.mpf('.01'),mp.mpf('.4'),mp.mpf('1.7'),mp.mpf('5'),mp.mpf('17')]:
        num=mp.quad(lambda x: K(r,x)*mp.cos(xi*x),[-r,0,r])
        exact=khat_closed(r,xi)
        err=abs(num-exact)
        mx=max(mx,err)
        if exact <= 0: raise AssertionError(('nonpositive multiplier',r,xi,exact))

minmult=mp.inf
arg=None
r=mp.mpf('1')
for k in range(1,2001):
    xi=mp.mpf(k)/20
    v=khat_closed(r,xi)
    if v<=0: raise AssertionError(('nonpositive',xi,v))
    if v<minmult: minmult,arg=v,xi

print('FIXED-RADIUS JENSEN FOURIER VERIFIER')
print('mp.dps =',mp.mp.dps)
print('max Fourier-transform discrepancy =',mp.nstr(mx,10))
print('dense positive-multiplier grid     = PASS')
print('smallest multiplier on grid        =',mp.nstr(minmult,12),'at xi =',mp.nstr(arg,8))
print('RESULT                             = PASS')
