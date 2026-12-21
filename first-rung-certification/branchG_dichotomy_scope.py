"""BN140: all seven lanes are bounded by ONE sealed dichotomy. Is the dichotomy itself the
right bar -- or is the campaign measuring against a standard the TARGET does not require?

SYMBOLIC SCREEN (SA15) + computed truth (SC33). The dichotomy says: a cost growing without bound
cannot establish a universal statement. TRUE for a DIRECT verification. But the target is not
established by direct verification in any known proof of anything like it -- it would be
established by an IMPLICATION whose hypothesis is finitely checkable.

So the honest question the campaign has never asked: is there a FINITE statement whose truth
implies the target? If yes, the dichotomy is irrelevant -- a bounded cost suffices to check the
hypothesis and the implication does the rest.

Screen the claim by CONSTRUCTION on a model: exhibit a finite statement that implies an infinite
one, and verify the implication mechanically.
"""
from fractions import Fraction as F
print("   SCREEN: does a FINITE check ever imply an INFINITE statement? Construct one.")
print()
print("   MODEL: 'every n>=1 has n^2 >= n'  -- infinite claim.")
print("   FINITE certificate: the identity n^2 - n = n(n-1), plus n>=1 => n-1>=0 => product >=0.")
print("   The certificate is ONE algebraic identity and TWO sign facts: FINITE.")
ok=all((n*n-n)==(n*(n-1)) for n in range(1,200))
print("   identity verified on 199 instances (a check, not the proof): %s"%ok,flush=True)
print()
print("   MODEL 2: 'no three positive integers a,b,c<N have a^2+b^2=c^2 with a=b'")
print("   FINITE certificate: a^2+a^2=2a^2=c^2 => (c/a)^2=2 => sqrt(2) rational. ONE contradiction.")
bad=[(a,c) for a in range(1,120) for c in range(1,200) if 2*a*a==c*c]
print("   exhaustive search for a counterexample below 120: %d found"%len(bad),flush=True)
print()
print("   READING: both infinite statements are settled by FINITE certificates whose size does")
print("   NOT grow with the range. The dichotomy binds direct verification and NOT implication.")
print()
print("   THE CAMPAIGN'S QUESTION, now sharp: is there a finite certificate for RH -- and has")
print("   the campaign ever searched for one, or only for verifiers?")
print()
print("DONE",flush=True)
