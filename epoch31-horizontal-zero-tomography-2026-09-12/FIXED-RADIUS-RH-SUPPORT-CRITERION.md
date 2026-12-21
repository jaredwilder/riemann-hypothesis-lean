# A fixed-radius Jensen support criterion for the critical line

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact geometric corollary of the positive Jensen zero kernel. This is an RH-equivalent representation, not an RH proof.

## 1. Positive Jensen field

Let `D` be a positive locally finite divisor in the plane and fix `r>0`. Define the extended nonnegative field

\[
J_r(c)=\sum_{w\in D}m_w
\log\frac r{|c-w|}\,\mathbf1_{0<|c-w|<r},
\]

with the natural value `+∞` at a zero center.

Because every summand is strictly positive exactly inside its radius-`r` open disc,

\[
\boxed{
\{c:J_r(c)>0\}
=\bigcup_{w\in\operatorname{supp}D}B(w,r).
}
\]

Thus the positivity set is precisely the morphological radius-`r` dilation of the zero set.

For an entire function, Jensen's formula identifies this divisor field with the circle-average logarithmic excess at every nonzero center where the analytic expression is finite.

## 2. Line-support equivalence at one fixed radius

Fix a vertical line `Re z=c_0`. Then

\[
\boxed{
\operatorname{supp}D\subseteq\{\Re z=c_0\}
\iff
J_r(c)=0\quad\text{for every }c\text{ with }|\Re c-c_0|\ge r.
}
\]

### Forward direction

If every zero lies on the line, every center at horizontal distance at least `r` from the line is at Euclidean distance at least `r` from every zero. Every kernel term vanishes.

### Reverse direction

Suppose a zero `w` has horizontal displacement

\[
d=|\Re w-c_0|>0.
\]

Move the center from `w` horizontally farther away from the line by any amount `s` satisfying

\[
\max(0,r-d)<s<r.
\]

Then `|c-w|=s<r`, so `J_r(c)>0`, while

\[
|\Re c-c_0|=d+s>r.
\]

This contradicts the asserted vanishing outside the tube.

No limit in `r` is needed. **Every single fixed radius gives an equivalent line-support criterion.**

## 3. Quantitative overhang formula

Let

\[
\Delta(D)=\sup_{w\in\operatorname{supp}D}|\Re w-c_0|.
\]

Assume the horizontal support is bounded and the divisor is nonempty. The union-of-discs identity gives

\[
\boxed{
\sup_{J_r(c)>0}|\Re c-c_0|
=r+\Delta(D).
}
\]

Therefore

\[
\boxed{
\Delta(D)
=\sup_{J_r(c)>0}|\Re c-c_0|-r.
}
\]

The largest horizontal violation is encoded by the outermost horizontal reach of the **binary positivity set alone**. Field amplitudes are unnecessary for this particular statistic.

## 4. Riemann xi corollary

Let `D_\xi` be the positive divisor of nontrivial zeros of the Riemann xi function, and take `c_0=1/2`. For every fixed `r>0`, define its radius-`r` Jensen zero field `J_{\xi,r}` as above.

Then

\[
\boxed{
\mathrm{RH}
\iff
J_{\xi,r}(c)=0
\quad\text{whenever}\quad
|\Re c-1/2|\ge r.
}
\]

Equivalently,

\[
\boxed{
\mathrm{RH}
\iff
\{J_{\xi,r}>0\}
\subseteq
\{|\Re c-1/2|<r\}.
}
\]

And quantitatively,

\[
\boxed{
\sup_\rho|\Re\rho-1/2|
=\sup_{J_{\xi,r}(c)>0}|\Re c-1/2|-r.
}
\]

The nontrivial zeta zeros lie in the bounded critical strip, so the horizontal supremum is finite.

## 5. Relation to Epoch 31

Epoch 31 formalized the local implication

\[
\text{positive / nonzero admissible disc excess}
\Longrightarrow
\text{an off-line zeta zero in that disc},
\]

and post-export work closed the strict interior-zero `=>` positive-excess direction under the exact analytic hypotheses.

The present theorem globalizes the geometry of that local detector:

> **At any fixed radius, the entire support pattern of the Jensen detector is exactly the radius-`r` thickening of the zero set. For xi, confinement of that one positivity pattern to the critical-line tube is equivalent to RH.**

This is a representation equivalence. It does not provide the new analytic bound needed to prove that confinement.

## 6. Novelty boundary

The union-of-discs support identity is an elementary consequence of the positive logarithmic Jensen kernel, and no novelty claim is made for that geometry in isolation. Its value here is as the clean terminal corollary of the 100-round detector program: the local certificate, zero-count field, Fourier tomography, and line-support target all become different readings of one fixed-radius positive field.
