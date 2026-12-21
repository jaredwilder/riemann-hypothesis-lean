"""BN147: is there ANY candidate whose cost SETTLES?

Every route died because a cost grew with the configuration. The campaign has never asked what
a settling cost would have to look like, so ask it CONSTRUCTIVELY: exhibit a decision procedure
on a growing family whose cost does NOT grow, and see what property makes that possible.

CONTROL FIRST + computed truth. Models:
  A  'is the list sorted'        -- cost grows with the list (must see every element)
  B  'is the first element 0'    -- cost CONSTANT, but the property is LOCAL
  C  'is the sum even'           -- cost grows (must see every element)
  D  'is the polynomial's leading coeff positive' -- cost CONSTANT, property LOCAL
The pattern to test: does a constant cost force the property to depend on boundedly many inputs?
"""
from fractions import Fraction as F
import random
def cost_sorted(L):
    c=0
    for i in range(len(L)-1):
        c+=1
        if L[i]>L[i+1]: return c,False
    return c,True
def cost_first_zero(L): return 1,(L[0]==0)
def cost_sum_even(L):
    c=0; s=0
    for x in L: c+=1; s+=x
    return c,(s%2==0)
def cost_lead_pos(L): return 1,(L[-1]>0)
print("   cost vs input size for four decision procedures (computed, CONTROL both answers)")
print("      n        sorted   first=0   sum even   lead>0")
random.seed(1)
for n in (10,100,1000,10000):
    L=[random.randint(0,9) for _ in range(n)]
    Ls=sorted(L)
    c1,_=cost_sorted(Ls); c2,_=cost_first_zero(L); c3,_=cost_sum_even(L); c4,_=cost_lead_pos(L)
    print("      %-8d %-8d %-9d %-10d %d"%(n,c1,c2,c3,c4),flush=True)
print()
print("   the two CONSTANT-cost procedures decide properties of boundedly many inputs;")
print("   the two GROWING ones decide properties that can be flipped by ANY single input.")
print()
print("   TEST that characterisation: can a single far input flip each answer?")
for nm,f in (("sorted",cost_sorted),("first=0",cost_first_zero),("sum even",cost_sum_even),("lead>0",cost_lead_pos)):
    L=[0]*50+[5]
    a=f(L)[1]
    L2=L[:]; L2[25]= -1 if nm!="sorted" else -1
    b=f(L2)[1]
    print("      %-10s flipped by changing element 25? %s"%(nm,a!=b),flush=True)
print()
print("DONE",flush=True)
