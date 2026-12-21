# Generic score-shell masking no-go

**Author:** Jared Wilder  
**Date:** 2026-09-14  
**Status:** exact asymptotic negative control inside the Epoch-40 adaptive shell. **RH remains open.**

Epoch 40 proves that under RH failure an adaptive Cayley-dominant zero has

\[
a_c\to A>0,
\qquad
\gamma_c=o(c),
\]

and that only off-line competitors inside an `O(1/L)` shell in scaled Cayley score can remain exponentially competitive at degree `N=2cL`.

This note records a hostile fact: **that shell is still large enough to contain arbitrarily accurate generic positive maskers.** Hence adaptive dominance plus legal-line removal cannot close RH by zero geometry alone.

## 1. Fixed vertical offsets remain inside the score shell

For fixed horizontal displacement `a` put

\[
\Sigma_c(a,\gamma)
:=c\log\left|
\frac{c+a+i\gamma}{c-a-i\gamma}
\right|.
\]

Uniformly for bounded `a`,

\[
\Sigma_c(a,\gamma)
=
\frac{2a}{1+(a^2+\gamma^2)/c^2}
+O(c^{-2}).
\tag{1}
\]

Let `a=a_c`, `gamma=gamma_c`, where `a_c->A` and `gamma_c=o(c)`. For every fixed `R`, uniformly for `|xi|<=R`, the mean-value theorem applied to (1) gives

\[
\boxed{
\Sigma_c(a_c,\gamma_c)
-
\Sigma_c(a_c,\gamma_c+\xi)
=
O_A\!\left(
\frac{|\gamma_c|R+R^2+1}{c^2}
\right).
}
\tag{2}
\]

At the Epoch-40 arithmetic scale `L=Theta(log log c)`,

\[
\boxed{
L\left|
\Sigma_c(a_c,\gamma_c)
-
\Sigma_c(a_c,\gamma_c+\xi)
\right|
\to0
}
\tag{3}
\]

for every fixed `R`.

Thus a fixed-width vertical packet at the same horizontal displacement lies not merely in the `O(1/L)` score shell, but asymptotically much deeper inside it.

## 2. Exact positive perfect masker

For a horizontally co-maximal positive packet distribution `nu`, the Epoch-32 kernel is

\[
K_\nu(u,v)
=2\cosh(A(u-v))\widehat\nu(u-v).
\]

There exists a positive probability measure `nu` whose characteristic function is

\[
\boxed{
\widehat\nu(t)=\operatorname{sech}(At).
}
\tag{4}
\]

Therefore

\[
\boxed{
K_\nu(u,v)=2
}
\tag{5}
\]

identically. The complete co-maximal negative defect is perfectly masked by a positive rank-one constant kernel.

This is the generic geometry no-go already recorded in Epoch 37.

## 3. Compact truncations preserve masking arbitrarily well

Let `nu_R` be `nu` restricted to `[-R,R]` and renormalized to total mass one. Since `nu` is a probability measure,

\[
\|\nu_R-\nu\|_{TV}\to0.
\]

Hence, uniformly for all real `t`,

\[
\boxed{
|\widehat\nu_R(t)-\widehat\nu(t)|
\le
\|\nu_R-\nu\|_{TV}
\to0.
}
\tag{6}
\]

On `L^2([-L,L])`, the corresponding kernel difference is

\[
2\cosh(A(u-v))
\bigl(\widehat\nu_R(u-v)-\operatorname{sech}(A(u-v))\bigr).
\]

Its operator norm is bounded by a constant times the total-variation error multiplied by the same hyperbolic scale carried by the isolated target packet. Consequently, for every `epsilon>0`, one may choose a **fixed** `R` such that the truncated positive packet has negative spectral defect at most `epsilon` times the isolated-target scale, uniformly for large `L`.

Thus compactly supported positive packet measures can approximate perfect masking arbitrarily well in the relevant relative norm.

## 4. Combine with adaptive score geometry

Fix such an `R`. By (3), every detuning in the support `[-R,R]` lies asymptotically inside the Epoch-40 near-dominant score shell at `L=Theta(log log c)`.

Therefore

\[
\boxed{
\text{the adaptive near-dominant score shell itself admits}
\text{ arbitrarily accurate generic positive maskers.}
}
\tag{7}
\]

This kills the hoped-for statement that Cayley dominance plus legal-line stripping leaves a geometrically coercive off-line packet.

## 5. Consequence

No theorem based only on

- positivity of packet weights;
- Cayley-score dominance;
- finite vertical support;
- local zero counts;
- generic endpoint/confluent geometry;

can by itself exclude masking of the adaptive dominant defect.

The remaining closure must use information **special to the actual zeta zero set / Euler side**: arithmetic phase relations, a pointwise zero-conditioned identity, PSD arithmetic retention, or another genuinely zeta-specific constraint.

This is a route kill, not an RH theorem.

\[
\boxed{\textbf{RH remains open.}}
\]
