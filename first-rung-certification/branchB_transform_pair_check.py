"""SC24's remedy: verify the transform pair NUMERICALLY against its own definition."""
import math
def h(r,t,c): return (math.exp(-t*t*(r-c)**2)+math.exp(-t*t*(r+c)**2))**2
def g_asserted(u,t,c):
    a=math.sqrt(math.pi/(2*t*t))
    return a*(math.exp(-u*u/(8*t*t))*(math.cos(2*c*u)+1)+math.exp(-u*u/(8*t*t)))
def g_numeric(u,t,c,R=400.0,N=8000):
    s=0.0
    for i in range(N+1):
        r=-R+2*R*i/N
        s+=h(r,t,c)*math.cos(r*u)
    return s*(2*R/N)/(2*math.pi)
print("   transform pair check: asserted g(u) vs numerical transform of h")
print("      t     c      u        g_asserted      g_numeric       ratio")
bad=0
for t,c in ((0.15,20.0),(0.2,30.0)):
    for u in (0.0,0.693147,1.098612,1.609438):
        ga=g_asserted(u,t,c); gn=g_numeric(u,t,c)
        r=ga/gn if gn!=0 else float('inf')
        if abs(r-1)>0.01: bad+=1
        print("      %-5.2f %-6.1f %-8.4f %-15.6e %-15.6e %.4f"%(t,c,u,ga,gn,r),flush=True)
print()
print("   settings where the asserted form is WRONG by more than 1%%: %d of 8"%bad,flush=True)
print()
print("   the correct transform of h = (A+B)^2 is the CONVOLUTION of (A+B)-hat with itself;")
print("   g_numeric IS that, computed directly from h without any closed form.")
print()
print("DONE",flush=True)
