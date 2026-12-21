# Fixed-radius Jensen zero tomography

**Author:** Jared Wilder  
**Extraction / synthesis date:** 2026-09-12  
**Status:** paper-proved theorem package extracted from the 100-round Epoch-31 Jensen branch; deterministic 70-digit verifier included. The underlying Jensen formula, Fourier/Hankel transform, and uniqueness of Fourier transforms are classical ingredients. The exact fixed-radius zero-tomography synthesis is the contribution recorded here.  
**RH status:** representation / reconstruction theorem. It does **not** prove RH.

## 1. The kernel hidden inside the Epoch-31 detector

Fix `r>0` and define the compactly supported logarithmic kernel on the plane

\[
k_r(z)=\log\frac r{|z|}\,\mathbf 1_{0<|z|<r}.
\]

Let a finite positive zero divisor be

\[
D=\sum_{j=1}^N m_j\delta_{w_j},\qquad m_j>0.
\]

Its fixed-radius Jensen field is

\[
J_r(c)=(k_r*D)(c)
      =\sum_jm_j\log\frac r{|c-w_j|}\,\mathbf1_{|c-w_j|<r}.
\]

Whenever `D` is the zero divisor of an analytic function and the usual Jensen hypotheses hold, this is exactly the circle-average excess

\[
J_r(c)=\frac1{2\pi}\int_0^{2\pi}
\log|f(c+re^{i\theta})|\,d\theta-\log|f(c)|.
\]

Epoch 31 used `J_r(c)` as a local yes/no detector. The stronger fact is that **the entire field at one single radius already contains the complete divisor**.

## 2. Fourier multiplier

Use the non-unitary Fourier convention

\[
\widehat g(\xi)=\int_{\mathbb R^2}g(x)e^{-i\xi\cdot x}\,dx.
\]

Because `k_r` is radial,

\[
\widehat{k_r}(\xi)
=2\pi\int_0^r\rho\log\frac r\rho\,J_0(|\xi|\rho)\,d\rho.
\]

For `|\xi|>0`, integrate by parts using

\[
\frac d{d\rho}\bigl(\rho J_1(|\xi|\rho)\bigr)
=|\xi|\rho J_0(|\xi|\rho).
\]

The boundary terms vanish, giving

\[
\boxed{
\widehat{k_r}(\xi)
=\frac{2\pi\bigl(1-J_0(r|\xi|)\bigr)}{|\xi|^2}.
}
\]

At the origin the continuous value is

\[
\boxed{\widehat{k_r}(0)=\frac{\pi r^2}{2}.}
\]

The integral representation

\[
J_0(t)=\frac1\pi\int_0^\pi\cos(t\sin\theta)\,d\theta
\]

shows `J_0(t)<1` for every real `t>0`: the integrand is at most one and is strictly below one on a set of positive measure. Therefore

\[
\boxed{\widehat{k_r}(\xi)>0\quad\text{for every real }\xi.}
\]

There are **no real Fourier zeros at any frequency**.

## 3. Fixed-radius injectivity theorem

### Theorem

For every fixed `r>0`, the map

\[
D\longmapsto J_r=k_r*D
\]

is injective on finite signed Borel measures on `\mathbb R^2`.

### Proof

If `k_r*D_1=k_r*D_2`, then

\[
\widehat{k_r}(\xi)
\bigl(\widehat D_1(\xi)-\widehat D_2(\xi)\bigr)=0
\]

for every real frequency. The multiplier is strictly positive, hence the two Fourier-Stieltjes transforms agree everywhere. Uniqueness of the Fourier transform of finite measures gives `D_1=D_2`. `\square`

Thus:

> **One exact fixed-radius Jensen excess field determines every zero location and every multiplicity. Multiple radii are not required for uniqueness.**

The 100-round run built a detector. The complete field is actually a tomograph.

## 4. Explicit inverse and conditioning

For nonzero frequency,

\[
\boxed{
\widehat D(\xi)
=
\frac{|\xi|^2}
{2\pi\bigl(1-J_0(r|\xi|)\bigr)}
\widehat{J_r}(\xi).
}
\]

The zero frequency is the total multiplicity and follows from

\[
\int_{\mathbb R^2}J_r(c)\,dc
=\frac{\pi r^2}{2}\,D(\mathbb R^2).
\]

Near zero frequency,

\[
\widehat{k_r}(\xi)=\frac{\pi r^2}{2}+O(|\xi|^2).
\]

At high frequency, `J_0(r|\xi|)=O(|\xi|^{-1/2})`, hence

\[
\widehat{k_r}(\xi)\sim\frac{2\pi}{|\xi|^2}.
\]

So exact inversion loses **two derivatives**, not exponentially many. The transform is smoothing, but only polynomially ill-conditioned at high frequency.

That matters operationally: the obstruction is precision/resolution, not non-identifiability.

## 5. A Poisson / circle-average identity

Distributionally,

\[
\boxed{
\Delta k_r
=-2\pi\delta_0+\frac1r\,\sigma_r,
}
\]

where `\sigma_r` is arclength measure on the radius-`r` circle. If `A_r` denotes normalized circle averaging, then

\[
\boxed{
-\Delta J_r=2\pi(I-A_r)D.
}
\]

Its Fourier multiplier is exactly `2\pi(1-J_0(r|\xi|))`, the numerator in the inverse above. This is the PDE form of the same tomography theorem.

## 6. Shrinking-radius recovery: an approximate identity

The kernel has total mass

\[
\int_{\mathbb R^2}k_r(c)\,dc=\frac{\pi r^2}{2}.
\]

Therefore

\[
\eta_r(c)=\frac{2}{\pi r^2}k_r(c)
\]

is a nonnegative unit-mass kernel supported in the radius-`r` disc. As `r\downarrow0`, `\eta_r` is an approximate identity. Consequently

\[
\boxed{
\frac{2}{\pi r^2}J_r
=\eta_r*D\ \longrightarrow\ D
}
\]

weakly as measures (and distributionally).

There are therefore two exact reconstruction regimes:

1. **one fixed radius:** invert the nonvanishing Fourier multiplier;
2. **shrinking radius:** the normalized Jensen field converges directly to the divisor.

## 7. The positivity set is the geometric dilation of the zeros

For a positive divisor,

\[
k_r(c-w)>0\iff 0<|c-w|<r.
\]

Ignoring the logarithmic singular point itself, this gives

\[
\boxed{
\{c:J_r(c)>0\}
=\bigcup_{w\in\operatorname{supp}D}B(w,r).
}
\]

So even the **binary support** of the detector is the radius-`r` morphological dilation of the zero set. The field values contain the additional information needed to resolve overlaps and multiplicities.

## 8. Center integration becomes exact zero counting

For any measurable center region `A`,

\[
I_A(r)=\int_AJ_r(c)\,dc.
\]

Every zero whose full radius-`r` disc is contained in `A` contributes exactly `\pi r^2/2`; every zero farther than `r` from `A` contributes zero. Thus

\[
\boxed{
\frac{\pi r^2}{2}N(A_{-r})
\le I_A(r)
\le\frac{\pi r^2}{2}N(A_{+r}).
}
\]

If a finite divisor has no zero on `\partial A`, then for sufficiently small `r` every zero is either fully inside or fully outside the boundary layer, and the sandwich collapses to the exact count

\[
\boxed{
I_A(r)=\frac{\pi r^2}{2}N(A)
\qquad\text{for all sufficiently small }r.
}
\]

This is the completed paper-level version of the old Epoch-31 `GAP904` route.

## 9. Global zeta / xi extension

The theorem above is stated first for finite measures because that is the cleanest exact form. The nontrivial-zero divisor of the Riemann xi function has polynomial counting growth (`N(T)=O(T\log T)`), hence defines a tempered measure. The kernel `k_r` is compactly supported and its reciprocal Fourier multiplier is smooth on the real frequency plane with only polynomial growth.

Accordingly the same multiplier argument extends, by standard tempered-distribution calculus, to the global xi zero divisor:

> **the complete fixed-radius Jensen-excess field of the entire Riemann xi function determines its complete nontrivial-zero divisor.**

This is an information-equivalence theorem, not an RH proof. Computing or proving the required global field properties remains as hard as obtaining new global information about the zeros.

For the meromorphic completed zeta `\Lambda`, the same statement applies to its signed divisor; the two known poles can be handled explicitly.

## 10. What the 100-round program had actually reached

The exported run had already sealed or tested the pieces that make this synthesis natural:

- an exact Jensen divisor equality (`222` / `K993`);
- nonnegative Jensen terms (`223e` / `K995`);
- strict positivity of the interior geometric weight (`224b` / `K996`);
- post-export closure of interior-zero `=>` positive excess (`Epoch31Gap905Full.lean`);
- the universal planar per-zero mass `\pi r^2/2` in the radial calculation (`211`, `212b`, `213` plus the angular factor);
- a blind fixed-radius detector with hostile controls.

The missing conceptual step was to stop treating the disc calculation as a scalar test and recognize the **field over the center variable as an invertible convolution**.

## 11. Magnitude boundary

This result is stronger than “a disc can detect a zero.” It says the full fixed-radius disc-excess field is an exact encoding of the zero divisor.

It does **not** supply the global inequality needed for RH. It replaces a detector viewpoint with a tomography viewpoint and proves that no information is lost by fixing one radius.
