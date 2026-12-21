# Two-edge harmonic positivity has the same critical-strip exponent barrier

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** no-go theorem for a natural attempt to combine the local defect probe with classical nonnegative trigonometric-polynomial prime positivity. **RH remains open.**

## 1. The sign-engineering idea

The pointwise prime barrier suggests changing the test so that its autocorrelation has a fixed sign at every prime-power logarithm. Then a classical nonnegative trigonometric polynomial in the height harmonics could turn `Lambda(n)>=0` into a deterministic prime-side sign.

There is a very natural construction that achieves exactly that sign.

Fix a smooth even nonnegative bump `phi` supported in `[-1/2,1/2]`, and for a fixed width

\[
0<\epsilon<\log2
\]
put

\[
\phi_\epsilon(u)=\epsilon^{-1/2}\phi(u/\epsilon).
\]

For `L>epsilon`, define the odd two-edge probe

\[
\boxed{
\psi_L(u)=\phi_\epsilon(u-L)-\phi_\epsilon(u+L).
}
\tag{1}
\]

Let

\[
C_\epsilon(t)
=\int\phi_\epsilon(u+t)\phi_\epsilon(u)\,du.
\]
Because `phi>=0`, `C_epsilon>=0`, and it is supported in `[-epsilon,epsilon]`.

The autocorrelation of (1) is exactly

\[
\boxed{
G_L(t)=2C_\epsilon(t)
-C_\epsilon(t-2L)-C_\epsilon(t+2L).
}
\tag{2}
\]

For every positive prime-power logarithm `log n>=log2`, the central positive lobe vanishes. Hence

\[
\boxed{G_L(\log n)\le0}
\tag{3}
\]
for every prime power.

Thus the desired sign engineering is real.

## 2. Classical harmonic positivity now works on the prime side

Let

\[
P(\theta)=\sum_{k=0}^Kb_k\cos(k\theta)
\]
be a nonzero nonnegative trigonometric polynomial with `b_k>=0`.

For the tuned prime terms

\[
P_L(kY)
=2\sum_n\frac{\Lambda(n)}{\sqrt n}
G_L(\log n)\cos(kY\log n),
\]
we obtain

\[
\sum_{k=0}^Kb_kP_L(kY)
=2\sum_n\frac{\Lambda(n)}{\sqrt n}
G_L(\log n)P(Y\log n)
\le0
\tag{4}
\]
by (3), `Lambda>=0`, and `P>=0`.

So this construction genuinely bypasses the oscillating cosine sign that blocked coefficient positivity in the single-height test.

## 3. Exact target strength

Let the hypothetical target quartet have horizontal displacement `a in (0,1/2)` and be tuned at the `k=1` height.

Since `psi_L` is odd, it is orthogonal to the target positive feature `cosh(au)`. Put

\[
M_{a,\epsilon}
=\int\phi_\epsilon(v)\cosh(av)\,dv>0.
\]

A direct translation calculation gives

\[
\boxed{
\langle\psi_L,\sinh(a\cdot)\rangle
=2M_{a,\epsilon}\sinh(aL).
}
\tag{5}
\]

Hence the target raw quartet contribution is

\[
\boxed{
D_{a,L}
=8M_{a,\epsilon}^2\sinh^2(aL)
\asymp_{a,\epsilon} e^{2aL}.
}
\tag{6}

For small fixed `epsilon`, `M_(a,epsilon)^2` is proportional to `epsilon`; this factor will cancel below.

## 4. The unavoidable k=0 compensation

At height zero the prime term is

\[
P_L(0)
=2\sum_n\frac{\Lambda(n)}{\sqrt n}G_L(\log n)
\le0.
\]

Only the negative cross lobe near `2L` contributes. Since `C_epsilon` is continuous and positive near zero, there are constants `c_phi,c'_phi>0` such that

\[
C_\epsilon(t)\ge c_\phi
\]
when `|t|<=c'_phi epsilon`.

Therefore

\[
|P_L(0)|
\ge
c_\phi
\sum_{|\log n-2L|\le c'_\phi\epsilon}
\frac{\Lambda(n)}{\sqrt n}.
\tag{7}
\]

For fixed `epsilon>0`, the prime number theorem and partial summation give

\[
\boxed{
\sum_{|\log n-2L|\le c'_\phi\epsilon}
\frac{\Lambda(n)}{\sqrt n}
\asymp_\epsilon e^L
}
\tag{8}
\]
as `L->infinity`.

Tracking the bump normalization more precisely gives the common width factor, so

\[
\boxed{|P_L(0)|\asymp_\phi \epsilon e^L.}
\tag{9}
\]

Meanwhile (6) gives

\[
D_{a,L}\asymp_{a,\phi}\epsilon e^{2aL}.
\tag{10}
\]

Thus

\[
\boxed{
\frac{|P_L(0)|}{D_{a,L}}
\asymp_{a,\phi}
e^{(1-2a)L}.
}
\tag{11}
\]

The attempt to narrow the edge packet does not improve this exponent: the same localization width multiplies both the target overlap squared and the prime mass in the cross-correlation lobe.

## 5. Nonnegative trigonometric polynomials cannot suppress b0

For every nonnegative trigonometric polynomial

\[
P(\theta)=b_0+\sum_{k>=1}b_k\cos(k\theta),
\]
its first Fourier coefficient satisfies

\[
|b_1|/2\le b_0,
\]
so

\[
\boxed{b_1\le2b_0.}
\tag{12}
\]

This is simply the bound `|hat P(1)|<=hat P(0)` for the nonnegative function `P`.

Therefore any harmonic combination that gives the target `k=1` term coefficient `b_1` necessarily carries a `k=0` compensation coefficient of comparable size.

Combining (11)--(12), the compensation-to-target ratio is bounded below in exponent by

\[
\boxed{e^{(1-2a)L}.}
\tag{13}
\]

Since every nontrivial horizontal displacement satisfies `a<1/2`, this ratio grows as the support increases.

## 6. The no-go theorem

> **Theorem (two-edge harmonic-positivity barrier).** For the odd separated-packet probes (1) with fixed positive edge width below `log 2`, classical nonnegative trigonometric-polynomial height combinations do make the von-Mangoldt prime contribution sign-definite. However, the compulsory zero-height harmonic has prime mass of order `epsilon e^L`, while a target off-line quartet at displacement `a<1/2` contributes only order `epsilon e^(2aL)`. Since every nonnegative trigonometric polynomial satisfies `b_1<=2b_0`, the resulting compensation/defect ratio grows like `e^((1-2a)L)`. Consequently this sign mechanism cannot become coercive by sending `L` to infinity anywhere inside the critical strip.

The construction solves the **phase sign** problem and immediately exposes an **exponent** problem.

## 7. Prime-gap avoidance does not rescue the architecture

One might try to center the negative cross lobe in a logarithmic interval containing no prime powers, eliminating (9). Near `x=e^(2L)`, however, a prime-free logarithmic gap has width tending rapidly to zero. If the packet width is shrunk to such a scale, (5)--(6) show that the target overlap squared shrinks by the same localization factor.

In the extreme natural scale `epsilon~e^(-2L)` one gets only

\[
D_{a,L}\asymp e^{-2(1-a)L},
\]
which decays for every `a<1` and cannot dominate the legal/archimedean background.

Thus exact prime avoidance trades away the defect signal itself.

This paragraph is a scaling diagnosis; obtaining the sharpest possible statement for arbitrary variable packet widths would require explicit prime-gap input and is not needed for the fixed-width theorem above.

## 8. Prior-art boundary and consequence

Nonnegative trigonometric-polynomial zero-free-region arguments are classical. The separated-packet autocorrelation trick is elementary harmonic analysis. The contribution of this note is the exact compatibility calculation showing that even when the classical prime-side sign is successfully manufactured, the critical-strip exponent `1-2a` reappears and blocks the route.

So the next multiplicative idea must do more than create a sign. It must avoid paying an `e^L` prime-scale compensation against an `e^(2aL)` defect.