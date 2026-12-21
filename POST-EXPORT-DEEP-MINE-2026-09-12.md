# Post-export deep mine — how far the 100-round RH program actually went

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** source-grounded post-export theorem extraction; **RH remains open**

This note answers a narrower question than the archival release: after reading the raw 100-round record as mathematics rather than as a sequence of round summaries, **what is the strongest coherent object the campaign actually reached?**

The answer is substantially stronger than the original “finite-window squared-displacement coordinate + Jensen-disc falsifier” headline.

## 1. The representation side reached horizontal tomography

For a finite zero window, Littlewood's moving-edge functional is

\[
L_T(a)=2\pi\sum_\rho m_\rho(\beta_\rho-a)_+.
\]

As a function of `a`, this is a convex piecewise-linear encoding of the complete **horizontal zero divisor**. Its exact inverse is

\[
\boxed{
\frac1{2\pi}D_a^2L_T
=\sum_\rho m_\rho\delta_{\beta_\rho}.
}
\]

Thus its slopes recover tail zero counts and its kinks recover the multiplicity carried at each horizontal coordinate. The original run already kernel-checked the lower and upper secant/count inequalities. The post-export mine added a dedicated pinned-Mathlib theorem proving exact slope/count recovery on every atom-free edge interval; GitHub Actions run `34742116729` is green.

This means the rectangular boundary branch did not stop at “a moment.” It reached an invertible finite-window horizontal representation.

## 2. The squared displacement was only one member of a full calculus

For a reflection-symmetric divisor about `c`, every horizontal absolute moment is encoded by the same potential:

\[
\boxed{
M_p
=2p(p-1)\int_c^\infty(a-c)^{p-2}H(a)\,da,
\qquad p>1,
}
\]

where `H=L/(2π)`. The Epoch-31 squared-displacement observable is merely the `p=2` member.

More generally, the second-pass extraction shows that every even convex additive horizontal penalty is recoverable from `H`. If `\phi` is even convex with `\phi(0)=0` and `\nu=d\phi'_+`, then

\[
\boxed{
\int\phi(x-c)d\mu(x)
=2\phi'_+(0)H(c)
+2\int_0^\infty H(c+t)d\nu(t).
}
\]

The exact centered second finite difference also has a direct local-mass interpretation:

\[
\boxed{
H(a-h)-2H(a)+H(a+h)
=\int(h-|x-a|)_+d\mu(x).
}
\]

So the reader has a stable multiscale local-zero interpretation without taking numerical derivatives.

There is also a complete no-go family: for reflection-symmetric `\mu`, **every centered odd additive statistic vanishes**, not just the first moment. Odd scalar readers cannot distinguish a reflection-paired RH violation.

## 3. The Jensen and Littlewood branches are one geometry

The later disc detector looked independent in the transcript. It is not.

Vertically integrate the Jensen logarithmic-disc kernel. Its horizontal kernel is

\[
K_r(x)=
2\left(\sqrt{r^2-x^2}-|x|\arccos(|x|/r)\right)
\quad(|x|<r),
\]

and zero outside the radius.

For horizontal divisor `\mu=H''`, the vertically integrated disc excess is

\[
V_r=K_r*\mu.
\]

Distributionally,

\[
K_r''=
\frac{2\,1_{|x|<r}}{\sqrt{r^2-x^2}}
-2\pi\delta_0,
\]

which gives the exact bridge

\[
\boxed{
V_r(x)=2\pi\left(\mathcal A_rH(x)-H(x)\right),
}
\]

where `\mathcal A_r` is the arcsine average over `[x-r,x+r]`.

So the vertically integrated Jensen detector is exactly an **arcsine convexity defect of the Littlewood potential**. Its positivity is another face of the convexity already seen in the boundary branch.

## 4. First tomography upgrade: one fixed horizontal Jensen radius is enough

The horizontal kernel has Fourier transform

\[
\boxed{
\widehat K_r(\xi)
=\frac{2\pi(1-J_0(r|\xi|))}{\xi^2},
\qquad
\widehat K_r(0)=\frac{\pi r^2}{2}.
}
\]

Since `J_0(t)<1` for every real `t>0`, this multiplier never vanishes. Therefore one fixed-radius vertically integrated Jensen profile determines the entire finite horizontal divisor. Shrinking the radius is not necessary for uniqueness.

For positive atomic divisors this inversion is also constructive: the support edge gives the extreme atom location, a near-edge value gives its multiplicity, subtraction exposes the next atom, and the process repeats.

For a reflection-symmetric finite divisor about `c`, the maximum horizontal displacement is read exactly from support width:

\[
\boxed{
\max|x-c|
=\frac{\operatorname{diam}(\operatorname{supp}V_r)-2r}{2}.
}
\]

The edge signal obeys the universal law

\[
K_r(r-\delta)
=\frac{4\sqrt2}{3\sqrt r}\delta^{3/2}
+O(\delta^{5/2}),
\]

which makes the near-line conditioning quantitative.

## 5. Strongest second-pass upgrade: one fixed radius reconstructs the full planar divisor

The full Jensen field contains still more information than its vertical projection.

Define

\[
k_r(z)=\log\frac r{|z|}\,\mathbf1_{0<|z|<r}
\]

on the plane, and let `D` be a finite signed zero divisor. Then

\[
J_r=k_r*D.
\]

The two-dimensional Fourier/Hankel transform is

\[
\boxed{
\widehat{k_r}(\xi)
=\frac{2\pi(1-J_0(r|\xi|))}{|\xi|^2},
\qquad
\widehat{k_r}(0)=\frac{\pi r^2}{2}.
}
\]

Again the multiplier is strictly positive at every real frequency. Hence:

\[
\boxed{
J_r\text{ for one fixed }r>0
\quad\Longleftrightarrow\quad
D
}
\]

for finite signed measures.

This is the strongest representation theorem extracted from the 100-round detector machinery: **one exact fixed-radius Jensen center field uniquely determines every finite zero location and multiplicity in the plane.** It is an information-equivalence theorem, not a new zeta bound.

The inverse multiplier grows like `|\xi|^2/(2π)` at high frequency, so inversion is polynomially ill-conditioned of order two rather than information-theoretically non-identifiable.

The same statement has the PDE form

\[
\boxed{-\Delta J_r=2\pi(I-A_r)D,}
\]

with `A_r` normalized circle averaging.

See `epoch31-horizontal-zero-tomography-2026-09-12/PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md`.

## 6. Center integration closes the old counting route

Epoch 31 had already kernel-checked the radial identity underlying the per-zero Jensen center-integral constant and left only the polar `2π` assembly as `GAP904`.

The paper-level completion is

\[
\boxed{
\int_{|c-w|<r}\log\frac r{|c-w|}\,dA(c)
=\frac{\pi r^2}{2}.
}
\]

For a center region `A`, with radius-`r` erosion `A_{-r}` and dilation `A_{+r}`,

\[
\boxed{
\frac{\pi r^2}{2}N(A_{-r})
\le
\int_AJ_r(c)\,dA(c)
\le
\frac{\pi r^2}{2}N(A_{+r}).
}
\]

If a finite divisor has no zero on the boundary of `A`, this becomes an exact count for all sufficiently small `r`.

## 7. What was already formally tied to the actual zeta object

The tomography synthesis sits beside, not instead of, the zeta-specific formal chain from the export:

- finite zeta-zero windows are proved finite;
- reflection stays inside the symmetric window;
- the signed first horizontal moment vanishes unconditionally;
- the squared-displacement energy vanishes iff every zero in the window is on the line;
- a positive energy at one height exhibits an off-line zeta zero;
- a lower energy bound gives a quantitative displacement lower bound;
- the energy is nondecreasing in height;
- RH is equivalent to vanishing of all finite-window energies;
- the Jensen-disc route is bound end-to-end to Mathlib's `riemannZeta` / `completedRiemannZeta` objects;
- post-export, interior zero `=>` strictly positive Jensen excess is kernel-checked;
- post-export, an exact atom-free secant/slope-count reconstruction theorem is also kernel-checked.

A second Lean probe, `Epoch31HorizontalTent.lean`, has now been added to formalize the exact tent-kernel second-difference identity; its CI result is tracked by the same pinned-Mathlib workflow.

## 8. The audit found an important weighting distinction

The Mathlib finite-window energy uses a `Finset` of distinct zero locations, so it weights each location once. Littlewood/Jensen divisor identities weight analytic multiplicity.

These two energies are not numerically identical if multiple zeros occur. They are nevertheless zero simultaneously:

\[
E_{\rm distinct}=0
\iff E_{\rm mult}=0
\iff \operatorname{supp}\mu\subseteq\{1/2\}.
\]

So the RH equivalence survives; quantitative statements must preserve the weighting convention.

## 9. Prior-art boundary

The component machinery is classical: Jensen/Poisson-Jensen, Littlewood's lemma, stop-loss transforms, Bessel/Hankel transforms, convex integral representations, approximate identities, and Fourier uniqueness.

Targeted searches did **not** locate a direct statement of the exact RH-specific synthesis developed here: the moving-edge zero-divisor calculus, the Jensen–Littlewood arcsine bridge, or the fixed-radius Jensen center field as an information-complete zero tomograph. That is plausible novelty evidence only, not a certified historical-priority claim. Specialist literature review remains required before asserting priority.

## 10. How far it goes — and exactly where it stops

The representation/falsification side is now essentially **information-complete** in the finite-divisor setting.

The estate has exact ways to encode and reconstruct the horizontal divisor, recover positions and multiplicities, compute every even convex horizontal penalty, reconstruct a full finite planar divisor from one fixed Jensen radius, count zeros through center integration, localize violations, and convert one rigorously positive zeta-specific observable into an off-line zero witness.

What it **does not** have is the one thing an affirmative RH proof needs:

\[
\boxed{
\text{a new analytic inequality / rigidity principle forcing }
\mu_T\text{ to be supported at }1/2\text{ for every }T.
}
\]

That is the true terminal bottleneck. Another equivalent coordinate or detector will not close it by itself.

The strongest accurate magnitude statement after two extraction passes is therefore:

> **The 100-round campaign reached enough exact machinery to reconstruct the finite zero geometry from its two principal boundary observables. Post-export synthesis makes the representation side essentially complete: Littlewood gives a full horizontal zero calculus and one fixed Jensen radius gives an injective planar zero tomograph. The remaining RH step is not representational; it is a genuinely new global inequality or rigidity theorem.**

## Public packet

See `epoch31-horizontal-zero-tomography-2026-09-12/` for the theorem statements, fixed-radius planar inversion, constructive support peeling, convex functional calculus, arcsine bridge, center-integrated count theorem, prior-art boundary, deterministic 70-digit verifiers and formal probes.
