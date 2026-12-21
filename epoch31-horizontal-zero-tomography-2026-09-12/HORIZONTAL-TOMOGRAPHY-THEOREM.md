# Horizontal zero tomography from a moving Littlewood edge

**Author:** Jared Wilder  
**Extraction / synthesis date:** 2026-09-12  
**Status:** exact finite-divisor theorem. The original Epoch-31 finite-sum backbone is kernel-checked, and the post-export exact gap-free secant reconstruction theorem is now also kernel-checked in pinned Mathlib. The distributional packaging and all-moment synthesis below remain paper proofs around those sealed finite facts.  
**RH status:** this is an equivalent coordinate / reconstruction theorem. It does **not** prove RH.

## 1. The object the 100-round run actually built

Fix a finite multiset of horizontal coordinates `x_j` with positive integer multiplicities `m_j`. Define the hinge potential

\[
H(a)=\sum_j m_j(x_j-a)_+,
\qquad (u)_+=\max(u,0).
\]

For the zeros `rho = beta + i gamma` of an analytic function in a finite rectangle, Littlewood's lemma gives exactly this object, up to the factor `2 pi`:

\[
\boxed{
L_T(a)=2\pi H_T(a)
      =2\pi\sum_{\rho\;\text{in the window}}m_\rho(\beta_\rho-a)_+.
}
\]

The original Epoch-31 campaign treated `L_T(a)` first as a boundary reader and later as a squared-displacement aggregate after integrating in `a`. The stronger statement is that the **entire function of the moving edge `a` is an injective encoding of the horizontal zero divisor**.

At exceptional edge positions passing through a zero, the usual contour formulation is read by continuous extension; the algebraic hinge potential itself is unambiguous there.

## 2. Exact inverse theorem

For every real `a`, the one-sided derivatives are

\[
\boxed{
H'_+(a)=-\sum_{x_j>a}m_j,
\qquad
H'_-(a)=-\sum_{x_j\ge a}m_j.
}
\]

Therefore

\[
\boxed{
H'_+(a)-H'_-(a)=\sum_{x_j=a}m_j.
}
\]

Equivalently, in the sense of distributions,

\[
\boxed{
D^2H=\sum_jm_j\delta_{x_j}.
}
\]

For the Littlewood boundary functional this becomes

\[
\boxed{
\frac1{2\pi}D_a^2L_T(a)
=
\sum_\rho m_\rho\,\delta_{\beta_\rho}(a).
}
\]

So the moving-edge boundary data recovers every horizontal coordinate `beta` occurring in the window, its total multiplicity at that coordinate, every tail count `# {rho : beta > a}`, the rightmost horizontal support point, and every horizontal moment that exists.

It does **not** recover the ordinates `gamma` or tell which horizontal coordinate is paired with which ordinate. The theorem is horizontal tomography, not full two-dimensional zero reconstruction.

### Elementary proof

For one atom, `h_x(a)=(x-a)_+` has slope `-1` for `a<x` and slope `0` for `a>x`. At `a=x` its left and right derivatives are `-1` and `0`. Positive weighted sums give the displayed formulas. The distributional second derivative of one hinge is `delta_x`; summing proves the measure identity.

## 3. Machine-checked finite reconstruction

Epoch 31 already sealed two generic Lean inequalities squeezing every secant slope between the relevant tail counts. For `a_1 <= a_2`, exported theorem `rh-reader-slope-counts-181` proves

\[
(a_2-a_1)\,#\{j:x_j\ge a_2\}
\le H(a_1)-H(a_2),
\]

and `rh-reader-slope-upper-182` proves

\[
H(a_1)-H(a_2)
\le
(a_2-a_1)\,#\{j:x_j>a_1\}.
\]

The post-export mine now closes the exact gap-free case in a dedicated pinned-Mathlib file:

`formal-probes/epoch31-quantitative-disc/Epoch31HorizontalTomography.lean`

If the open interval `(a_1,a_2)` contains no horizontal atom, theorem

`epoch31_edgePotential_secant_exact_of_gap`

proves

\[
\boxed{
H(a_1)-H(a_2)
=(a_2-a_1)\,#\{j:x_j\ge a_2\}.
}
\]

GitHub Actions run `34742116729` completed successfully. The step **Kernel check horizontal tomography secant theorem** is green against the same pinned Mathlib environment used by the Epoch-31 quantitative Jensen probes.

Thus the local tomography statement is no longer only an inference from upper/lower bounds: **between kinks, the boundary potential exactly returns the right-tail atom count through its secant slope, and this finite statement is kernel-checked.** The distributional formula is the concise continuum packaging of these finite piecewise-linear facts.

## 4. Complete horizontal moment hierarchy

Fix a center `c`. For every real `p>1`, Tonelli/Fubini gives

\[
\begin{aligned}
\int_c^\infty (a-c)^{p-2}H(a)\,da
&=\sum_{x_j>c}m_j
  \int_c^{x_j}(a-c)^{p-2}(x_j-a)\,da\\
&=\frac1{p(p-1)}
  \sum_{x_j>c}m_j(x_j-c)^p.
\end{aligned}
\]

Hence

\[
\boxed{
\sum_{x_j>c}m_j(x_j-c)^p
=p(p-1)\int_c^\infty(a-c)^{p-2}H(a)\,da.
}
\]

The first absolute moment is the endpoint case

\[
\sum_{x_j>c}m_j(x_j-c)=H(c).
\]

### Reflection-symmetric family

If the divisor is invariant under `x -> 2c-x`, then for `p>1`

\[
\boxed{
M_p:=\sum_jm_j|x_j-c|^p
=2p(p-1)\int_c^\infty(a-c)^{p-2}H(a)\,da,
}
\]

and

\[
\boxed{M_1=2H(c).}
\]

For zeta, `c=1/2` and `L_T=2 pi H_T`, so

\[
\boxed{
M_p(T)
=\frac{p(p-1)}{\pi}
\int_{1/2}^{1}(a-1/2)^{p-2}L_T(a)\,da
\qquad(p>1),
}
\]

with

\[
\boxed{M_1(T)=\frac1\pi L_T(1/2).}
\]

The squared-displacement identity discovered in Epoch 31 is exactly the `p=2` member:

\[
\boxed{
\sum_\rho m_\rho(\beta_\rho-1/2)^2
=\frac{2}{\pi}\int_{1/2}^{1}L_T(a)\,da.
}
\]

So the run went materially farther than “one aggregate”: **the whole family of horizontal absolute moments is already latent in the same boundary data.**

## 5. RH finite-window corollaries

For a reflection-symmetric finite zeta window, all terms of `H_T(a)` are nonnegative. Therefore, for any `a>1/2`,

\[
L_T(a)>0
\quad\Longrightarrow\quad
\exists\rho\text{ in the window with }\beta_\rho>a,
\]

which refutes RH for that zero.

Conversely, if

\[
L_T(a)=0\qquad\text{for every }a>1/2,
\]

then no zero of the window lies to the right of the critical line; reflection forces every zero in the window onto the line.

A simple quantitative tail bound also falls out immediately. For `delta>0`,

\[
H_T(a)\ge \delta\,N_T(a+\delta),
\]

so

\[
\boxed{
N_T(a+\delta)
\le\frac{L_T(a)}{2\pi\delta}.
}
\]

Thus a certified upper bound on the boundary potential is automatically a certified zero-density bound to the right of a farther edge.

## 6. Distinct zeros versus multiplicity: an important audit

Two different finite-window coordinates coexist in Epoch 31 and must not be silently identified.

The later Mathlib zeta-window theorems use a `Finset C`. They therefore sum each **distinct zero location once**:

\[
E_{\rm distinct}(T)=\sum_{\rho\text{ distinct}}(\beta_\rho-1/2)^2.
\]

Littlewood's lemma and Jensen's divisor formula count analytic zeros **with multiplicity**:

\[
E_{\rm mult}(T)=\sum_\rho m_\rho(\beta_\rho-1/2)^2.
\]

These are not numerically identical if multiple zeros exist. They are, however, support-equivalent:

\[
E_{\rm distinct}(T)=0
\iff
E_{\rm mult}(T)=0
\iff
\text{every zero in the window has }\beta=1/2.
\]

Accordingly, the RH equivalence is unaffected, while quantitative constants must retain the chosen weighting convention.

## 7. Formal receipts supporting this packet

The exported Epoch-31 cable marks the following ingredients `KERNEL_CHECKED`:

- `rh-edge-integral-is-square-172b` — one-atom squared-displacement integral;
- `rh-positive-part-edge-integral-174` — hinge integral;
- `rh-edge-integral-sum-175` — finite-sum/integral exchange and square identity;
- `rh-edge-reader-convex-179c` — convexity;
- `rh-reader-slope-counts-181` — lower secant/count bound;
- `rh-reader-slope-upper-182` — upper secant/count bound;
- `rh-zeta-window-first-moment-unconditional-192` — finite zeta window and reflection cancellation;
- `rh-zeta-aggregate-bound-localises-zeros-199` — aggregate upper bound localizes every zero;
- `rh-zeta-window-equivalence-201` — zero energy iff all window zeros are on the line;
- `rh-quantitative-refutation-203b` — lower aggregate bound gives an explicit displacement lower bound;
- `rh-aggregate-monotone-in-height-204` — monotonicity in height;
- `rh-global-equivalence-205` — all finite-window energies vanish iff all open-strip zeta zeros lie on the line;
- `rh-one-positive-reading-kills-it-207` — one positive window energy refutes the global line statement.

Post-export, `epoch31_edgePotential_secant_exact_of_gap` adds a fresh exact reconstruction receipt. The distributional inverse and complete real-`p` moment hierarchy are still stated at paper-proof level rather than mislabeled as formalized.

## 8. Magnitude

The strongest accurate headline is:

> **Across a finite height window, the complete moving-edge Littlewood boundary functional is a horizontal tomography of the zero divisor: its second derivative is the horizontal zero measure, its slopes are zero counts, and its weighted integrals recover every horizontal absolute moment. The exact local slope/count reconstruction between atoms is now kernel-checked.**

That is stronger than the original Epoch-31 release language, which foregrounded only the first and second moments and a finite-window RH equivalence.

It remains a representation theorem. A proof of RH would still require a new bound forcing this recovered measure to be supported at `1/2` for every height.
