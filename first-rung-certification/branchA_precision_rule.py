"""K476's discharge: the PRECISION RULE.

The series is  H(z) = sum_j (-1)^j z^{2j}/(2j)! * m_j.
Cancellation cost = log10( max_j |term_j| / |H(z)| ) digits.  Both are computable:
the largest term from the moments directly, and |H(z)| from a trusted high-precision run.

Compute, for a ladder of z: the largest term, the value, the required digits, and the
term index where the series must be truncated (term below the value's last digit).
"""
from mpmath import mp, mpf, exp, pi, quad, factorial, log10, nstr
mp.dps=90
def Phi(u):
    s=mpf(0)
    for n in range(1,12):
        n=mpf(n)
        s+=(2*pi**2*n**4*exp(mpf(9)*u)-3*pi*n**2*exp(mpf(5)*u))*exp(-pi*n**2*exp(4*u))
    return s
K=70
mom=[quad(lambda u: u**(2*j)*Phi(u),[0,4],maxdegree=10) for j in range(K)]
print("   precision rule for the alternating moment series")
print("      z      largest term      |H(z)|            digits lost   K needed")
for z in (20,40,60,85,120):
    z=mpf(z)
    terms=[z**(2*j)/factorial(2*j)*mom[j] for j in range(K)]
    H=sum((-1)**j*terms[j] for j in range(K))
    big=max(abs(t) for t in terms)
    lost=log10(big/abs(H)) if H!=0 else mpf('inf')
    Kneed=next((j for j in range(K) if abs(terms[j])<abs(H)*mpf(10)**-20), K)
    print("      %-6s %-17s %-17s %-13s %s"%(nstr(z,4),nstr(big,8),nstr(abs(H),8),nstr(lost,6),Kneed),flush=True)
print()
print("   RULE: working precision must exceed (digits lost) + (digits wanted).")
print("   The digits lost grow with z; read the column to size any future run.")
print()
print("DONE",flush=True)
