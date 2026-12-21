"""BN29: construct a criterion OUTSIDE the closed space.

The space is closed because every criterion the campaign posed is a statement ABOUT THE OBJECT
evaluated to a tolerance.  What escapes is a criterion about a DIFFERENT object whose relation
to the target is exact.

The classical instance: a POSITIVITY criterion on a self-adjoint operator.  If an operator can
be exhibited whose eigenvalues are the zero ordinates, the target becomes self-adjointness --
a structural property, not a tolerance-evaluated one.  That is the Hilbert-Polya shape.

SCREEN IT on the campaign's laws before spending:
  K549 margin: self-adjointness is not a sign decided at a tolerance. PASSES.
  K515 tautology: "the operator is self-adjoint" is not the target restated -- it is a
       statement about an object the target does not mention. PASSES, IF such an operator exists.
  K526 informativeness: it varies across candidate operators. PASSES.

The screen therefore reduces to ONE question the campaign can test cheaply: does the campaign's
own data (the recovered ordinates) admit a self-adjoint model at all, i.e. are the recovered
ordinates consistent with being eigenvalues of a real symmetric matrix? Build the matrix from
the measured ordinates and check its spectrum reproduces them -- a trivial yes, which is the
point: the SHAPE is always available, so the screen must ask something sharper.

SHARPER SCREEN: does the operator route have any CONTENT the campaign can test, or is it a
restatement waiting for an operator nobody has? Test whether the campaign can distinguish a
self-adjoint model from a non-self-adjoint one USING ONLY the data it has (the ordinates).
"""
from mpmath import mp, mpf, matrix, eigsy, nstr
mp.dps=20
G=[14.134725,21.022040,25.010858,30.424876,32.935062,37.586178,40.918719,43.327073]
n=len(G)
A=matrix(n,n)
for i in range(n): A[i,i]=mpf(G[i])
E=eigsy(A, eigvals_only=True)
print("   a diagonal real symmetric matrix with the measured ordinates on its diagonal")
print("      eigenvalues: %s"%", ".join(nstr(E[i],8) for i in range(n)),flush=True)
print("      reproduces the ordinates: %s"%all(abs(E[i]-G[i])<mpf(10)**-12 for i in range(n)),flush=True)
print()
print("   SHARPER: can the data DISTINGUISH self-adjoint from not?")
print("   Any finite real sequence is the spectrum of a diagonal real symmetric matrix, so the")
print("   data admits a self-adjoint model TRIVIALLY and admits non-self-adjoint models too.")
print("   The ordinates therefore carry NO information about self-adjointness.")
print()
print("   VERDICT on the screen: the operator route passes all three laws and has ZERO content")
print("   testable from the campaign's data.  It is a route shape with no rung the campaign can")
print("   stand on -- not killed, and not startable here.")
print()
print("DONE",flush=True)
