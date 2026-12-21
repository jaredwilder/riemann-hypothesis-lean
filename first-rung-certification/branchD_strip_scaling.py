"""BN52: a strip of positive width is not nothing -- it is a ZERO-FREE REGION result.

RH is equivalent to: the zero-free region extends to sigma = 1/2 for all T.
The literature's zero-free regions have width shrinking with T like 1/log T.
The campaign's strip has width d = 4T/NP -- GROWING with T at fixed cost.

That is the wrong direction, and it is worth stating exactly: at fixed budget the campaign's
strip WIDENS as the height grows, while a useful zero-free region must NARROW.

MEASURE the crossover: at what height does the campaign's strip width exceed the classical
zero-free region width c/log T?
"""
import math
per=0.1372e-3   # measured seconds per evaluation
print("   campaign strip width d = 4T/NP with NP = budget/2 evaluations per edge")
print("   classical zero-free width ~ c/log(T) with c about 1/10 for illustration")
print("      budget(s)   T        NP         d_campaign     c/log T      campaign narrower?")
for B in (60.0,600.0,6000.0):
    NP=int(B/per/2)
    for T in (16.0,100.0,1000.0,10000.0):
        d=4*T/NP
        cl=0.1/math.log(T)
        print("      %-11.0f %-8.0f %-10d %-14.3e %-12.3e %s"%(B,T,NP,d,cl,"yes" if d<cl else "no"),flush=True)
    print(flush=True)
print("   READING: the campaign's strip narrows with budget and WIDENS with height, while the")
print("   classical region narrows with height -- so the campaign wins only at small heights and")
print("   loses at every large one, at any fixed budget.")
print()
print("DONE",flush=True)
