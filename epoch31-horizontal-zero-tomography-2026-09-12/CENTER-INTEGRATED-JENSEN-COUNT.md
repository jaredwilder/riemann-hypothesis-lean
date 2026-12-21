# Center-integrated Jensen excess: exact zero-count kernel and boundary sandwich

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** paper-level closure of the planar constant / boundary sandwich. Epoch 31 already kernel-checked the radial integral and its cutoff limit; the two-dimensional polar assembly in this note has not yet been Lean-sealed.  
**RH status:** generic analytic/divisor tool, not an RH proof.

## 1. The kernel

For `r>0`, define

\[
k_r(z)=\log\frac r{|z|}\,\mathbf1_{0<|z|<r}.
\]

For a locally finite positive zero divisor

\[
D=\sum_wm_w\delta_w,
\]

define the divisor-form Jensen excess at center `c`

\[
J_r(c)=\sum_wm_w k_r(c-w).
\]

Where the usual analytic hypotheses of Jensen's formula hold and the center is not a zero, this is exactly the circle-average excess.

## 2. One zero contributes a universal planar mass

Translation invariance reduces the full-plane integral to

\[
\int_{|c|<r}\log\frac r{|c|}\,dA(c).
\]

Polar coordinates give

\[
\begin{aligned}
\int_{|c|<r}\log\frac r{|c|}\,dA(c)
&=2\pi\int_0^r\rho\log\frac r\rho\,d\rho\\
&=2\pi\frac{r^2}{4}\\
&=\boxed{\frac{\pi r^2}{2}}.
\end{aligned}
\]

Epoch 31 already kernel-checked the hard one-dimensional part:

- `rh-per-zero-weight-splits-211`;
- `rh-radial-weight-integral-212b`;
- `rh-correction-vanishes-213`.

Thus the exported `GAP904` was not a missing mathematical idea: it was the unformalized angular `2 pi` / polar-coordinate assembly. This note closes that step on paper while preserving the fact that it is not yet a Lean receipt.

## 3. Exact interior/exterior count sandwich

Let `A` be a measurable planar region. Define

- the radius-`r` erosion
  \[
  A_{-r}=\{w:B(w,r)\subseteq A\};
  \]
- the radius-`r` dilation
  \[
  A_{+r}=\{w:\operatorname{dist}(w,A)<r\}.
  \]

Integrate the Jensen divisor excess over the centers in `A`:

\[
I_A(r)=\int_AJ_r(c)\,dA(c).
\]

Tonelli gives

\[
I_A(r)=\sum_wm_w\int_{A\cap B(w,r)}
\log\frac r{|c-w|}\,dA(c).
\]

The kernel is nonnegative. If `w in A_{-r}`, its entire radius-`r` disc is integrated and its contribution is exactly `pi r^2/2`. If `w notin A_{+r}`, it contributes zero. Every other zero contributes between zero and the full constant. Therefore

\[
\boxed{
\frac{\pi r^2}{2}\,N_D(A_{-r})
\le I_A(r)
\le
\frac{\pi r^2}{2}\,N_D(A_{+r}),
}
\]

where zeros are counted with multiplicity.

This is a robust zero-counter with an explicit geometric boundary uncertainty rather than a grid-coverage heuristic.

## 4. Immediate certificates

Because `N_D` is integer-valued, a rigorous upper enclosure

\[
I_A(r)<\frac{\pi r^2}{2}
\]

implies

\[
N_D(A_{-r})=0.
\]

More generally,

\[
N_D(A_{-r})
\le
\left\lfloor\frac{2I_A(r)}{\pi r^2}\right\rfloor.
\]

A rigorous lower enclosure on `I_A(r)` constrains the number of zeros in the dilation `A_{+r}`.

This is the clean mathematical version of Epoch-31 result `K980`, which numerically observed the position-independent per-zero constant and called the angular factor `GAP904`.

## 5. Why this matters operationally

A scan of isolated discs always risks coverage bookkeeping. Integrating over a continuum of centers converts the same local Jensen detector into a region count with only an `r`-thick geometric boundary layer. That is a more natural target for interval integration and subdivision algorithms.

It still does not make the affordable numerical range new zeta information: any claimed zeta application must certify the center integral itself and must operate in a region where the analytic hypotheses are valid.
