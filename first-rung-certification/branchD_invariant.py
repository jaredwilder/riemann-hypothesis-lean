"""BN53: a method whose dependence on the height runs the RIGHT way.

The campaign's strip widens with T because the sample count is spread over the whole height.
A region that NARROWS with T must spend MORE samples per unit height as T grows -- i.e. the
sample spacing must follow the ZERO SPACING, which shrinks like 2*pi/log(T).

So set the spacing to a fixed fraction of the local zero spacing rather than a fixed fraction
of the height. Then NP ~ T*log(T)/(2*pi*f) and the certified distance d is set by the spacing
rule d >= 4*spacing, giving d ~ 8*pi*f/log(T) -- NARROWING with T like 1/log T, the classical
shape.

TEST the arithmetic of that design and report the resulting widths at the same budgets.
"""
import math
per=0.1372e-3
print("   design: spacing = f * (local zero spacing 2 pi / log T) ; d = 4 * spacing")
print("      f        T        NP needed        time(s)      d = 8 pi f / log T")
for f in (0.25,0.1):
    for T in (16.0,100.0,1000.0,10000.0):
        sp=2*math.pi*f/math.log(T)
        NP=int(T/sp)
        d=4*sp
        print("      %-8.2f %-8.0f %-16d %-12.1f %.4e"%(f,T,NP,2*NP*per,d),flush=True)
    print(flush=True)
print("   READING: d now NARROWS with T like 1/log T, the classical shape, and the cost grows")
print("   like T log T -- which is the price of the right dependence.")
print()
print("   campaign's OLD widths at 1 min for comparison: 2.93e-4, 1.83e-3, 1.83e-2, 1.83e-1")
print()
print("DONE",flush=True)
