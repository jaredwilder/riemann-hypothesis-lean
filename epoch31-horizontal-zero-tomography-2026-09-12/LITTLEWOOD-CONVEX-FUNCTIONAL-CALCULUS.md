# Littlewood horizontal tomography: finite differences and convex functional calculus

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact finite-divisor synthesis. Several constituent hinge, convexity, secant/count, finite-window, and squared-energy lemmas were already kernel-checked in Epoch 31.

## 1. The moving edge is a stop-loss transform

For a finite horizontal divisor

\[
\mu=\sum_jm_j\delta_{x_j}
\]

define

\[
H(a)=\int(x-a)_+\,d\mu(x).
\]

Littlewood's lemma produces exactly this object, up to the factor `2\pi`, for zeros in a rectangle as the left edge `a` moves.

The run already proved convexity and two-sided secant/count inequalities. The stronger completion is

\[
D^2H=\mu
\]

in the sense of distributions.

## 2. Exact finite-difference tomography

No limiting derivative is required. For every `h>0`,

\[
\boxed{
H(a-h)-2H(a)+H(a+h)
=
\int (h-|x-a|)_+\,d\mu(x).
}
\]

The second difference is the horizontal zero measure convolved with a triangular tent kernel.

Consequences:

- it is always nonnegative;
- it is zero iff there is no horizontal mass in `(a-h,a+h)`;
- after division by `h`, it converges to the atom mass `\mu(\{a\})` as `h\downarrow0`;
- a grid of finite differences gives a stable multiscale histogram of horizontal zero mass without differentiating noisy data.

This is the discrete counterpart of the distributional identity `H''=\mu` and is closer to what a certified computation would actually use.

## 3. Every centered odd additive statistic is blind

Suppose `\mu` is invariant under reflection `x\mapsto2c-x`. For every odd function `\psi` for which the finite sum is defined,

\[
\boxed{
\int\psi(x-c)\,d\mu(x)=0.
}
\]

The first-moment cancellation discovered early in Epoch 31 is therefore one instance of a complete no-go family: **all centered odd additive statistics vanish whether or not the support lies on the line.**

A detector based only on such a statistic is structurally blind to reflection-paired violations.

## 4. General nonnegative gauges

Conversely, let `\phi:\mathbb R\to[0,\infty)` satisfy

\[
\phi(0)=0,
\qquad
\phi(u)>0\quad(u\ne0).
\]

Then for any finite positive divisor

\[
\boxed{
E_\phi(c)=\int\phi(x-c)\,d\mu(x)=0
\iff
\operatorname{supp}\mu\subseteq\{c\}.
}
\]

The Epoch-31 squared-displacement energy is the special choice `\phi(u)=u^2`. There is an infinite family of exact finite-window RH energies; the square is not mathematically unique.

The choice of gauge can therefore be made for **conditioning**, not logic.

## 5. Convex functional calculus from the Littlewood reader

Let `\phi` be even and convex with `\phi(0)=0`. On `[0,\infty)`, let `\nu=d\phi'_+` be its nonnegative second-derivative measure. The standard convex representation is

\[
\phi(u)
=\phi'_+(0)|u|
+\int_0^\infty(|u|-t)_+\,d\nu(t).
\]

If `\mu` is reflection-symmetric about `c`, then

\[
\int(|x-c|-t)_+\,d\mu(x)=2H(c+t),
\]

and `\int|x-c|\,d\mu=2H(c)`. Hence

\[
\boxed{
\int\phi(x-c)\,d\mu(x)
=
2\phi'_+(0)H(c)
+2\int_0^\infty H(c+t)\,d\nu(t).
}
\]

So the moving-edge Littlewood boundary reader computes **every even convex additive horizontal statistic**, not merely the first two moments.

## 6. Moment hierarchy as one corollary

For `\phi(u)=|u|^p`, `p>1`,

\[
\boxed{
\sum_jm_j|x_j-c|^p
=2p(p-1)\int_0^\infty t^{p-2}H(c+t)\,dt.
}
\]

The Epoch-31 squared-displacement identity is exactly `p=2`.

For `p=1`,

\[
\sum_jm_j|x_j-c|=2H(c).
\]

Thus the same edge data contains the complete absolute-moment hierarchy.

## 7. Jensen–Littlewood bridge revisited

The vertically integrated fixed-radius Jensen kernel satisfies

\[
V_r(a)=K_r*\mu(a).
\]

Since `\mu=H''`, distributional integration by parts gives

\[
\boxed{
V_r(a)=2\pi\bigl(\mathcal A_rH(a)-H(a)\bigr),
}
\]

where `\mathcal A_r` is the arcsine average over `[a-r,a+r]`.

The Jensen detector is therefore one particular **convexity defect functional** of the same Littlewood potential. The two branches are not separate tricks; they are two calculi on one horizontal measure.

## 8. Magnitude

The correct synthesis is now:

> **The moving-edge Littlewood functional is a complete horizontal zero-divisor coordinate. Its finite differences are tent-smoothed zero counts; its distributional second derivative is the divisor; and by convex integral representation it computes every even convex horizontal penalty.**

The old squared-displacement theorem is one useful coordinate inside this larger calculus.
