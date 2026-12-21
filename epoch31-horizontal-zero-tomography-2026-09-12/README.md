# Epoch 31 zero tomography — how far the 100-round run actually goes

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** post-export theorem extraction and synthesis from the 100-round RH campaign. **RH remains open.**

This packet records the strongest coherent structure recovered by mining the raw Epoch-31 mathematics rather than treating the round summaries as the endpoint.

The ceiling is now materially stronger than the original “finite-window squared-displacement coordinate + Jensen-disc falsifier” headline:

> **The Littlewood moving-edge data is a complete horizontal-divisor coordinate, and the full Jensen excess field at one single fixed radius is an injective encoding of the entire finite planar zero divisor.**

The missing RH step is therefore not another detector or representation. It is a new global analytic inequality / rigidity principle that forces the represented divisor onto `Re(s)=1/2`.

## 1. Littlewood horizontal tomography

For a finite zero window,

\[
L_T(a)=2\pi\sum_\rho m_\rho(\beta_\rho-a)_+
\]

is a convex piecewise-linear encoding of the complete horizontal zero divisor. Distributionally,

\[
\boxed{
\frac1{2\pi}D_a^2L_T
=\sum_\rho m_\rho\delta_{\beta_\rho}.
}
\]

Its one-sided slopes recover right-tail zero counts, its kinks recover horizontal multiplicities, and its exact finite second differences are triangularly smoothed local zero counts:

\[
H(a-h)-2H(a)+H(a+h)
=\int(h-|x-a|)_+\,d\mu(x).
\]

The same moving-edge potential computes every even convex additive horizontal statistic. The squared-displacement energy from Epoch 31 is only one member of that calculus.

## 2. Jensen and Littlewood are two transforms of one measure

Vertically integrating the Jensen logarithmic-disc field produces

\[
V_r(x)=K_r*\mu(x),
\]

with

\[
K_r(x)=2\left(\sqrt{r^2-x^2}-|x|\arccos(|x|/r)\right)\mathbf1_{|x|<r}.
\]

The exact bridge is

\[
\boxed{
V_r(x)=2\pi\bigl(\mathcal A_rH(x)-H(x)\bigr),
}
\]

where `H=L/(2π)` and `\mathcal A_r` is the arcsine average on `[x-r,x+r]`.

Thus the circular Jensen detector is, after vertical projection, an **arcsine convexity defect** of the rectangular Littlewood potential.

## 3. Stronger second-pass result: one fixed Jensen radius recovers the planar divisor

Let

\[
k_r(z)=\log\frac r{|z|}\,\mathbf1_{0<|z|<r}
\]

and let `D` be any finite signed divisor / finite signed Borel measure on the plane. The fixed-radius Jensen field is

\[
J_r=k_r*D.
\]

Its two-dimensional Fourier multiplier is

\[
\boxed{
\widehat{k_r}(\xi)
=\frac{2\pi\bigl(1-J_0(r|\xi|)\bigr)}{|\xi|^2}
}
\]

for nonzero frequency, with continuous value `πr²/2` at zero. Since `J_0(t)<1` for every real `t>0`, this multiplier is strictly positive at **every real frequency**.

Therefore:

\[
\boxed{
J_r\text{ at one fixed }r>0
\quad\Longleftrightarrow\quad
D
}
\]

at the finite-measure level. One radius has no Fourier blind spots. The inverse loses two derivatives at high frequency, so the practical issue is conditioning / precision rather than missing information.

This is stronger than the shrinking-radius reconstruction already in the packet: the whole family of radii is unnecessary for uniqueness.

See `PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md`.

## 4. Constructive one-radius consequences

For a finite positive atomic horizontal divisor, one fixed profile admits a direct support-edge peeling algorithm: the right support endpoint identifies the rightmost atom, a near-edge value gives its multiplicity, subtraction exposes the next atom, and the process repeats.

For a reflection-symmetric divisor about `c`,

\[
\boxed{
\max_j|x_j-c|
=\frac{\operatorname{diam}(\operatorname{supp}V_r)-2r}{2}.
}
\]

Thus the largest horizontal violation in an isolated finite symmetric window is read exactly from one fixed-radius profile's support width.

The outer edge also has the universal asymptotic

\[
K_r(r-\delta)
=\frac{4\sqrt2}{3\sqrt r}\delta^{3/2}
+\frac{\sqrt2}{15r^{3/2}}\delta^{5/2}
+O(\delta^{7/2}),
\]

which quantifies the detector's near-support conditioning and gives the leading multiplicity coefficient.

See `HORIZONTAL-SUPPORT-PEELING-AND-EDGE-LAW.md`.

## 5. Center integration counts zeros

The planar Jensen kernel has exact mass

\[
\int_{\mathbb R^2}k_r(c)\,dc=\frac{\pi r^2}{2}.
\]

Hence for a center region `A`,

\[
\boxed{
\frac{\pi r^2}{2}N(A_{-r})
\le
\int_AJ_r(c)\,dA(c)
\le
\frac{\pi r^2}{2}N(A_{+r}).
}
\]

For a finite divisor with no zero on `∂A`, the sandwich becomes the exact count for all sufficiently small radii. This is the paper-level closure of the old Epoch-31 `GAP904` direction.

## 6. Formal backbone

The packet is not built on narrative claims. Exported Epoch-31 Lean receipts already kernel-check the generic hinge square integral, finite sum/integral exchange, convexity, both secant/count inequalities, finite zeta-window construction, localization by squared energy, zero-energy equivalence, quantitative refutation, height monotonicity, global finite-window equivalence, and the “one positive reading refutes the line statement” theorem.

Post-export, `formal-probes/epoch31-quantitative-disc/Epoch31HorizontalTomography.lean` proves exact local slope/count reconstruction on an atom-free edge interval. GitHub Actions run `34742116729` completed successfully.

The two-dimensional fixed-radius Fourier inversion, convex functional calculus, support peeling and edge law are explicitly published at **paper-proof + deterministic-verifier** status rather than mislabeled as Lean-sealed.

## 7. Verification

The extended 70-digit verifier independently checks:

- the 2D Fourier/Hankel multiplier identity;
- strict positivity on a dense frequency grid;
- the exact tent finite-difference identity;
- the absolute-moment hierarchy;
- profile mass `M πr²/2`;
- constructive edge peeling;
- the `δ^(3/2)` support-edge law;
- the support-width displacement identity.

Recorded maximum 2D transform discrepancy: `7.24e-71`. The verifier reports `RESULT = PASS`.

## 8. Files

- `PLANAR-ONE-RADIUS-JENSEN-TOMOGRAPHY.md` — strongest second-pass theorem: one fixed Jensen radius determines the complete finite planar divisor.
- `HORIZONTAL-TOMOGRAPHY-THEOREM.md` — Littlewood inverse theorem, slopes, multiplicities and moment hierarchy.
- `LITTLEWOOD-CONVEX-FUNCTIONAL-CALCULUS.md` — exact finite differences, odd-statistic no-go family, nonnegative gauges and all even convex penalties.
- `JENSEN-LITTLEWOOD-ARCSINE-BRIDGE.md` — explicit vertical kernel and arcsine bridge.
- `ONE-RADIUS-JENSEN-TOMOGRAPHY.md` — fixed-radius horizontal Fourier inversion.
- `HORIZONTAL-SUPPORT-PEELING-AND-EDGE-LAW.md` — constructive atomic inversion, support-width criterion and universal `3/2` edge law.
- `JENSEN-TOMOGRAPHY-COROLLARY.md` — shrinking-radius approximate identity and isolated-coordinate recovery.
- `CENTER-INTEGRATED-JENSEN-COUNT.md` — zero-count sandwich / `GAP904` paper closure.
- `SECOND-PASS-PRIOR-ART-AND-MAGNITUDE.md` — classical boundary, targeted search and magnitude adjudication.
- `verify_jensen_tomography_extended.py` + `extended_tomography_verifier.out.txt` — deterministic second-pass verifier and receipt.

## 9. Magnitude

The strongest accurate assessment after the second extraction pass is:

> **The representation side of the 100-round program is essentially information-complete. The moving-edge Littlewood data reconstructs the finite-window horizontal divisor and all even convex horizontal observables; the full Jensen center field at a single fixed radius reconstructs the complete finite planar divisor. The two successful detector branches are explicitly linked. What remains for RH is not another coordinate but a new global inequality or rigidity theorem forcing the recovered horizontal measure to collapse to `Re(s)=1/2`.**

That is substantial mathematical progress in representation / falsification machinery. It is not a proof or disproof of RH, and no off-critical zeta zero has been produced.
