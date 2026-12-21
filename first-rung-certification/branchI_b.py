"""BN180: build the adversary designed to preserve the SECOND moment too.
A reflection quadruple {z, zbar, 1-z, 1-zbar} with z = s+it has
  sum p0 = 4, p1 = 2 (since z+1-z = 1 twice), p2 = sum of squares.
Two on-line pairs at heights g,h give p0 = 4, p1 = 2, p2 = 2(1/4-g^2)+2(1/4-h^2) ... compute.
So: given the quadruple at (s,t), SOLVE for the two on-line heights g,h that match p2 as well.
If solvable with real g,h, the second moment is defeated too and the ladder continues to p3.
Truth computed. Separation predicate scaled to the ERROR (SA19 law).
"""
from mpmath import mp, mpf, mpc, pi, nstr, sqrt
mp.dps=30
half=mpf(1)/2
s=half+mpf('0.3'); t=mpf('13.5')
z=mpc(s,t); quad=[z,mp.conj(z),1-z,1-mp.conj(z)]
def pk(S,k): return sum(w**k for w in S)
# on-line pair at height g: half+ig, half-ig
def pair(g): return [mpc(half,g),mpc(half,-g)]
print("   the quadruple's moments:  p0=%s  p1=%s  p2=%s"%(nstr(pk(quad,0),8),nstr(pk(quad,1),8),nstr(pk(quad,2),8)),flush=True)
# two pairs at g,h:  p0=4, p1=2, p2 = 2*(1/4-g^2) + 2*(1/4-h^2) = 1 - 2g^2 - 2h^2
tgt=pk(quad,2)
print("   two on-line pairs give p0=4, p1=2, p2 = 1 - 2g^2 - 2h^2")
need = (1-tgt)/2          # = g^2 + h^2
print("   matching p2 requires g^2 + h^2 = %s"%nstr(need,12),flush=True)
real = mp.im(need)==0 and mp.re(need)>0
print("   is that solvable in real heights? %s"%("YES" if real else "NO"),flush=True)
if real:
    g=sqrt(mp.re(need)/2); h=g
    S_off = quad
    S_on  = pair(g)+pair(h)
    print("      chose g = h = %s"%nstr(g,12),flush=True)
    print("      order   off-line quad          two on-line pairs      |diff|        separates? (err 1e-20)")
    for k in (0,1,2,3,4):
        A=pk(S_off,k); B=pk(S_on,k); d=abs(A-B)
        print("      %-7d %-22s %-22s %-13s %s"%(k,nstr(A,10),nstr(B,10),nstr(d,6),
              "YES" if d>mpf('1e-20') else "no"),flush=True)
print()
print("DONE",flush=True)
