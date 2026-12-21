"""BN148: the correspondence says flip-sensitive => growing cost. But EVERY theorem about an
infinite family is flip-sensitive in that sense, and theorems are proved anyway.

So the correspondence must bound DECIDING BY EXAMINATION, not proving. Test that distinction
CONSTRUCTIVELY: exhibit a flip-sensitive property whose truth is established at CONSTANT cost --
not by examining inputs, but by a structural argument.
"""
from fractions import Fraction as F
print("   flip-sensitive properties settled at CONSTANT cost by structure, not examination")
print()
print("   P1: 'every n>=1 has n(n+1) even'   -- FLIPPABLE by any single n if it failed there")
def check_by_examination(N):
    c=0
    for n in range(1,N+1):
        c+=1
        if (n*(n+1))%2!=0: return c,False
    return c,True
for N in (10,1000,100000):
    c,v=check_by_examination(N)
    print("      by examination to %-8d cost %-8d verdict %s"%(N,c,v),flush=True)
print("      by STRUCTURE: n and n+1 are consecutive, one is even, product even.  cost = 1 step")
print()
print("   P2: 'no n>=1 has 4 | n^2+2'   -- the campaign's own banked lemma, FLIPPABLE by any n")
def check2(N):
    c=0
    for n in range(1,N+1):
        c+=1
        if (n*n+2)%4==0: return c,False
    return c,True
for N in (10,1000,100000):
    c,v=check2(N)
    print("      by examination to %-8d cost %-8d verdict %s"%(N,c,v),flush=True)
print("      by STRUCTURE: n^2 mod 4 is 0 or 1, so n^2+2 mod 4 is 2 or 3, never 0.  cost = 2 cases")
print()
print("   VERIFY the structural claims on the residues (computed truth):")
res=sorted({(n*n)%4 for n in range(1,500)})
print("      n^2 mod 4 over 499 values: %s"%res,flush=True)
print("      so n^2+2 mod 4 in %s -- 0 absent: %s"%(sorted({(r+2)%4 for r in res}), 0 not in {(r+2)%4 for r in res}),flush=True)
print()
print("   READING: both properties are flip-sensitive AND settled at constant cost -- by")
print("   STRUCTURE. The correspondence bounds EXAMINATION, and the campaign built only")
print("   examiners for twenty-eight epochs.")
print()
print("DONE",flush=True)
