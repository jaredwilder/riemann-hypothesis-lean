#!/usr/bin/env python3
"""Exact integer/rational analytic primitives for theta-kernel certificates.

No floating point is used for proof decisions. Independent replay: Python 3 stdlib.
The integrand is the positive Riemann Xi theta kernel in the x=4u coordinate.
Only finite matrix inequalities are certified; no RH claim.
"""
from fractions import Fraction as F

S = 10**90

def floor_div(a,b):
    assert b>0
    return a//b

def ceil_div(a,b):
    assert b>0
    return -(-a//b)

def mul_lo(a,b):
    assert a>=0 and b>=0
    return (a*b)//S

def mul_hi(a,b):
    assert a>=0 and b>=0
    return ceil_div(a*b,S)

def down(q): return (q.numerator*S)//q.denominator

def up(q): return ceil_div(q.numerator*S,q.denominator)

def arctan_br(k, terms=75):
    # alternating arctan series: even truncation is lower, odd upper
    val=F(0)
    lo=hi=None
    for i in range(terms):
        val+=F((-1)**i,(2*i+1)*k**(2*i+1))
        if i%2:lo=val
        else:hi=val
    return lo,hi

p5lo,p5hi=arctan_br(5)
p239lo,p239hi=arctan_br(239)
PI_LO=down(16*p5lo-4*p239hi)
PI_HI=up(16*p5hi-4*p239lo)
assert 3*S<PI_LO<PI_HI<ceil_div(22*S,7)

def exp_pos_br(z):
    """Bounds exp(z) by Taylor + geometric remainder; z rational, 0<=z<=7."""
    assert 0<=z<=7
    total=F(1);term=F(1)
    for i in range(1,80):
        term*=z/i;total+=term
    next_term=term*z/80
    assert z<F(81)
    return down(total),up(total+next_term/(1-z/F(81)))

# Rational facts used in analytic tails.
assert exp_pos_br(F(3))[0]>=20*S
assert exp_pos_br(F(27,4))[1]<=1000*S
assert exp_pos_br(F(1))[0]>F(8,3)*S


def exp_neg_point(z,lower):
    """Rigorous exp(-z) bound, z nonnegative fixed-point integer.
    Reduce z/2^k <= 1/4, bracket alternating Taylor, then square.
    """
    assert z>=0
    shifts=0
    while z>(S//4)*(2**shifts):shifts+=1
    if lower:t=ceil_div(z,2**shifts)
    else:t=z//(2**shifts)
    # exact alternating Taylor enclosure for t/S<=1/4
    term_lo=term_hi=S
    low=high=S
    for i in range(1,70): # through 69 (odd)
        term_lo=mul_lo(term_lo,t)//i
        term_hi=ceil_div(mul_hi(term_hi,t),i)
        if i%2:
            low-=term_hi
            if i!=69:high-=term_lo
        else:
            low+=term_lo
            high+=term_hi
    # low <= S_69(t) <= exp(-t) <= S_68(t) <= high
    low=max(0,low)
    for _ in range(shifts):
        low=mul_lo(low,low)
        high=mul_hi(high,high)
    return low if lower else high


def damp_br(n,exlo,exhi):
    zlo=mul_lo(PI_LO*n*n,exlo)
    zhi=mul_hi(PI_HI*n*n,exhi)
    return exp_neg_point(zhi,True),exp_neg_point(zlo,False)
