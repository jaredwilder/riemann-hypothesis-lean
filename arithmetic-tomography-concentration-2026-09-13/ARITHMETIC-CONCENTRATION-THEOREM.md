# Zero-density to tomography: exact transfer and `1/log T` concentration

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact transfer theorem conditional only on a stated classical zero-density estimate; the Selberg/Jutila estimate supplies that input unconditionally for zeta. **Not an RH proof.**

## 1. Horizontal divisor and tail count

Let

\[
D_T=\sum_{\substack{\rho=\beta+i\gamma\\0<\gamma\le T}}m_\rho\,\delta_{\beta}
\]

be the multiplicity-weighted horizontal divisor of nontrivial zeta zeros with positive ordinate up to `T`.

Define the standard right-tail count

\[
N(\sigma,T)=D_T((\sigma,1])
\qquad(1/2\le\sigma\le1).
\]

The functional equation and conjugation imply reflection symmetry about `1/2`.

Let

\[
H_T(a)=\int (x-a)_+\,dD_T(x).
\]

This is the Littlewood moving-edge / stop-loss potential recovered in Epoch 31, up to the published factor `2 pi` in the contour normalization.

## 2. Exact layer-cake identity

For every `a in [1/2,1]`,

\[
(x-a)_+=\int_a^1\mathbf1_{\sigma<x}\,d\sigma.
\]

Tonelli gives

\[
\boxed{H_T(a)=\int_a^1N(\sigma,T)\,d\sigma.}
\tag{1}
\]

Thus the classical zero-density function is literally the tail derivative of the horizontal tomograph.

This is the missing arithmetic interpretation of the moving-edge reader: zero-density estimates are **a priori upper bounds on the tomograph itself**.

## 3. Exact moment identity

For every `p>0`, define

\[
M_p(T)=\int |x-1/2|^p\,dD_T(x)
=\sum_{0<\gamma\le T}m_\rho|\beta_\rho-1/2|^p.
\]

Reflection symmetry and layer-cake for powers give

\[
\boxed{
M_p(T)=2p\int_0^{1/2}t^{p-1}N(1/2+t,T)\,dt.
}
\tag{2}
\]

The Epoch-31 squared-displacement energy is the case `p=2`:

\[
M_2(T)=4\int_0^{1/2}t\,N(1/2+t,T)\,dt.
\]

The first absolute displacement is

\[
M_1(T)=2H_T(1/2)=2\int_{1/2}^1N(\sigma,T)\,d\sigma.
\]

## 4. Feed in a near-line zero-density theorem

Assume that for one fixed `c>0`, uniformly for `1/2 <= sigma <= 1`,

\[
N(\sigma,T)
\le A_c\,T\log T\,T^{-c(\sigma-1/2)}.
\tag{ZD_c}
\]

Selberg proved this shape with `c=1/4`; Jutila's refinement permits every fixed `c<1`, with the implied constant depending on `c`.

Write `L=log T`.

### Moving-edge bound

From (1), for `delta>=0`,

\[
\begin{aligned}
H_T(1/2+\delta)
&\le A_cT L\int_\delta^{1/2}e^{-cLt}\,dt\\
&\le \frac{A_c}{c}T e^{-cL\delta}.
\end{aligned}
\]

Hence

\[
\boxed{H_T(1/2+\delta)\ll_c T^{1-c\delta}.}
\tag{3}
\]

At the critical edge itself,

\[
\boxed{H_T(1/2)\ll_c T.}
\tag{4}
\]

This makes precise the `order T` sibling bound that the raw Epoch-31 ledger mentioned but never extracted into a theorem packet.

### All finite horizontal moments

Using (2) and extending the positive integral to infinity,

\[
\begin{aligned}
M_p(T)
&\le 2pA_cTL\int_0^\infty t^{p-1}e^{-cLt}\,dt\\
&=2A_c\Gamma(p+1)c^{-p}T(\log T)^{1-p}.
\end{aligned}
\]

Therefore

\[
\boxed{M_p(T)\ll_{c,p}T(\log T)^{1-p}\qquad(p>0).}
\tag{5}
\]

In particular,

\[
\boxed{M_1(T)\ll T,\qquad M_2(T)\ll T/\log T.}
\tag{6}
\]

These are unconditional consequences of the published zero-density input, not assumptions of RH.

## 5. Probability / Wasserstein form

Let

\[
Z(T)=D_T(\mathbb R)
\]

be the total number of nontrivial zeros up to `T`, counted with multiplicity, and normalize

\[
\nu_T=\frac{D_T}{Z(T)}.
\]

Riemann-von Mangoldt gives `Z(T) asymp T log T`. Dividing (5) by `Z(T)` yields

\[
\boxed{
\int|x-1/2|^p\,d\nu_T(x)
\ll_{c,p}(\log T)^{-p}.
}
\tag{7}
\]

For `p>=1`, transport to a point mass has only one possible target coupling, so

\[
W_p(\nu_T,\delta_{1/2})^p
=\int|x-1/2|^p\,d\nu_T(x).
\]

Therefore

\[
\boxed{
W_p(\nu_T,\delta_{1/2})
\ll_{c,p}\frac1{\log T}
\qquad(1\le p<\infty).
}
\tag{8}
\]

This is a compact statement of what the arithmetic side already forces: the normalized horizontal zero divisor converges to the critical-line atom in every finite Wasserstein metric at scale `1/log T`.

## 6. Exponential tail after the natural rescaling

Reflection symmetry gives exactly

\[
\nu_T\bigl(|x-1/2|>\delta\bigr)
=\frac{2N(1/2+\delta,T)}{Z(T)}.
\]

Thus `(ZD_c)` and Riemann-von Mangoldt give

\[
\boxed{
\nu_T\bigl(|x-1/2|>\delta\bigr)
\ll_c T^{-c\delta}.
}
\tag{9}
\]

Set

\[
Y_T=(\log T)(x-1/2).
\]

Then

\[
\boxed{
\Pr_{\nu_T}(|Y_T|>u)\ll_c e^{-cu}.
}
\tag{10}
\]

So the arithmetic side supplies a uniform exponential-tail bound for the **rescaled horizontal tomograph**.

## 7. What this changes in the campaign

The original Epoch-31 bottleneck said no contour-family inequality forced the squared aggregate below order height. That remains true internally to that branch.

But once the classical zero-density theorem is imported as an arithmetic input, the tomograph is constrained much more structurally:

- the moving-edge potential has the explicit tail bound (3);
- every finite horizontal moment is bounded by (5);
- normalized horizontal displacement is `O(1/log T)` in every finite Wasserstein metric;
- the scaled displacement has exponential tails.

This is genuine external force on the recovered measure.

It still does not force **support** at `1/2`; `FINITE-P-VS-SUPPORT-NOGO.md` isolates that remaining gap.
