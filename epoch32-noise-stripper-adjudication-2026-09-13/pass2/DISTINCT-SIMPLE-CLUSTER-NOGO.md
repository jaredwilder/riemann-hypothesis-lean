# The no-uniform-cluster-floor theorem survives simplicity

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** strengthening of the first adjudication no-go.

The first adjudication proved that, in the unrestricted finite-multiset quartet family, no positive lower bound on the most negative cluster eigenvalue can be uniform in partner count and arrangement.

Exact repeated multiplicity is not essential.

Fix the target quartet and a finite near-line partner construction that gives

\[
-\varepsilon<\lambda_{\min}(Q)<0.
\]

Suppose the construction uses repeated copies of a partner parameter `(b,xi)` to amplify a positive frame direction. Replace those copies by distinct parameters

\[
(b_k,\xi_k)\to(b,\xi)
\]

with all pairs `(b_k,xi_k)` different and with `b_k>0`.

Each feature vector

\[
c_{b,\xi}(u)=\cosh(bu)e^{i\xi u},
\qquad
s_{b,\xi}(u)=\sinh(bu)e^{i\xi u}
\]

depends continuously on `(b,xi)` in `L^2([-L,L])`. Therefore the resulting finite-rank Hermitian operator depends continuously on all partner parameters in operator norm, and its eigenvalues depend continuously on those parameters.

Because the original inequalities are strict, sufficiently small distinct perturbations preserve

\[
-2\varepsilon<\lambda_{\min}(Q)<0.
\]

Hence:

> **Corollary.** The infimum of the relative negative floor is zero even if every partner quartet is required to have a distinct parameter pair and unit multiplicity, provided arbitrarily close partners are permitted.

So a theorem saying that a large fraction of zeta zeros are simple does not, by itself, repair the generic constant-floor strategy. A useful zeta-specific rescue must control **local complexity/separation/geometry**, not merely multiplicity.
