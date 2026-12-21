#!/usr/bin/env python3
"""Exact rational Gram positivity audit for the T01 endpoint-witness theorem.

Checks M_N = [integral_[0,1]^2 (u+v)^(j+k) du dv] and its LDL^T
decomposition. Does not prove the full functional-analytic theorem.
"""
from fractions import Fraction as F
from math import factorial
import argparse

def moment_matrix(n):
    return [[F(2 ** (j + k + 2) - 2, (j + k + 1) * (j + k + 2))
             for k in range(n + 1)] for j in range(n + 1)]

def exact_ldlt(a):
    size = len(a)
    low = [[F(int(i == j)) for j in range(size)] for i in range(size)]
    pivots = []
    for j in range(size):
        d = a[j][j] - sum(low[j][k]**2 * pivots[k] for k in range(j))
        assert d > 0, (j,d)
        pivots.append(d)
        for i in range(j+1,size):
            low[i][j]=(a[i][j]-sum(low[i][k]*pivots[k]*low[j][k]
                                   for k in range(j)))/d
    for i in range(size):
        for j in range(size):
            assert sum(low[i][k]*pivots[k]*low[j][k] for k in range(size)) == a[i][j]
    return pivots

def minimal_N(d):
    n=0
    while d**(n+1)/factorial(n+1)>F(1,2):
        n+=1
    return n

def certify(d):
    assert d>=0
    n=minimal_N(d)
    m=moment_matrix(n)
    pivots=exact_ldlt(m)
    det=F(1)
    for p in pivots: det*=p
    tr=sum(m[i][i] for i in range(n+1))
    lower=det/tr**n  # lower bound for smallest eigenvalue of M_N
    assert lower>0 and d**(n+1)/factorial(n+1)<=F(1,2)
    if n: assert d**n/factorial(n)>F(1,2)
    return n,lower

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("diameters",nargs="*",default=["1","2","3","4","6","7"],
                        help="exact nonnegative rational, e.g. 3/2")
    args=parser.parse_args()
    for s in args.diameters:
        d=F(s)
        n,lower=certify(d)
        print(f"d={d} N={n} exact_LDLT=PASS lambda_min(M)>={lower} "
              f"(approx {float(lower):.5g})")

if __name__=="__main__":
    main()
