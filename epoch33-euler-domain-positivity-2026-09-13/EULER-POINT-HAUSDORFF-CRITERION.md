# Euler-point Hausdorff criterion in the absolutely convergent Euler domain

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact RH-equivalent reformulation / operational bridge. **RH remains open.**  
**Prior-art boundary:** Hausdorff/Stieltjes moment reformulations of RH were already public in 2026, notably Armando Luis Francisco (Zenodo 19490547, April 2026) and Rouyea–Bourgeois (August 2026). No priority claim is made for the broad moment architecture. The point here is the explicit centering at a real Euler-product point `s0>1`, where every coefficient is obtained from absolutely convergent prime sums.

## 1. Centered spectral coordinate

Put

\[
\Xi_c(u):=\xi\!\left(\frac12+u\right).
\]

The functional equation makes `Xi_c` even. Pair the zeros as `±u_rho`, and define

\[
v_\rho:=-u_\rho^{-2}.
\]

Because `sum |u_rho|^-2 < infinity`, the paired genus-zero product gives

\[
\Xi_c(u)=\Xi_c(0)\prod_{\rho/\pm}
\left(1-\frac{u^2}{u_\rho^2}\right).
\]

Now set

\[
\lambda=-u^{-2},
\qquad
F(\lambda):=
 u\,\frac{\xi'}{\xi}\!\left(\frac12+u\right).
\]

Since `u Xi_c'(u)/Xi_c(u)` is even in `u`, `F` is a single-valued meromorphic function of `lambda` away from `lambda=0`. Logarithmic differentiation of the paired product gives the exact partial-fraction identity

\[
\boxed{
F(\lambda)=2\sum_{\rho/\pm}
\frac{v_\rho}{v_\rho-\lambda}.
}
\tag{1}
\]

Every pole is genuine: if several zeros have the same paired node, their multiplicities add and the residue is nonzero.

Under RH, `u_rho=i gamma_rho`, hence

\[
\boxed{v_\rho=\gamma_\rho^{-2}>0.}
\tag{2}
\]

Conversely, `v_rho>0` forces `u_rho^2<0`, hence `Re rho=1/2`.

## 2. Center at any real Euler-product point

Fix

\[
0<x<4,
\qquad
u_0=x^{-1/2},
\qquad
s_0=\frac12+\nu_0>1.
\]

Define the Taylor coefficients of `F` at `lambda=-x` by

\[
\boxed{
A_k(x):=
\frac{x^k}{k!}F^{(k)}(-x),
\qquad k\ge0.
}
\tag{3}
\]

If RH holds, substitute (1):

\[
A_k(x)
=2\sum_{\rho/\pm}
\frac{v_\rho}{v_\rho+x}
\left(\frac{x}{v_\rho+x}\right)^k.
\tag{4}
\]

Set

\[
y_\rho(x):=\frac{x}{v_\rho+x}\in(0,1),
\qquad
w_\rho(x):=\frac{2v_\rho}{v_\rho+x}>0.
\]

Then

\[
\boxed{
A_k(x)=\sum_{\rho/\pm}w_\rho(x)y_\rho(x)^k.
}
\tag{5}
\]

Thus `A_k(x)` is a Hausdorff moment sequence: it is the moment sequence of the finite positive measure

\[
\mu_x=\sum_{\rho/\pm}w_\rho(x)\delta_{y_\rho(x)}
\]
on `[0,1]`.

## 3. Converse: one Euler point already sees every off-line zero

Assume conversely that the sequence `A_k(x)` is a Hausdorff moment sequence. Then for some finite positive measure `mu` on `[0,1]`,

\[
A_k(x)=\int_0^1 y^k\,d\mu(y).
\]

For `|z|<1`, Taylor expansion at `lambda=-x` gives

\[
F(-x+xz)
=\sum_{k\ge0}A_k(x)z^k
=\int_0^1\frac{d\mu(y)}{1-yz}.
\tag{6}
\]

The right side is holomorphic on

\[
\mathbb C\setminus[1,\infty).
\]

Under the affine change

\[
\lambda=-x+xz,
\]
this is exactly

\[
\mathbb C\setminus[0,\infty).
\]

Therefore the germ of `F` at `lambda=-x` admits a holomorphic continuation to the whole slit plane `C \ [0,infinity)`.

But the actual `F` from (1) is meromorphic there. Any off-critical zero has

\[
v_\rho\notin[0,\infty),
\]
so it would produce a genuine nonreal pole of `F` inside the slit plane. Uniqueness of analytic continuation forbids this.

Hence every `v_rho` is positive real, and RH follows.

We have proved:

> **Theorem (Euler-point Hausdorff criterion).** For every fixed `x in (0,4)`, with `A_k(x)` defined by (3),
> \[
> \boxed{
> RH
> \iff
> \{A_k(x)\}_{k\ge0}
> \text{ is a Hausdorff moment sequence.}
> }
> \tag{7}
> \]

One real point in the absolutely convergent Euler half-plane is enough.

## 4. Complete-monotonicity / beta-lattice form

By Hausdorff's theorem, (7) is equivalent to

\[
\boxed{
(-1)^m\Delta^m A_k(x)\ge0
\qquad(k,m\ge0).
}
\tag{8}
\]

Under RH, (4) gives the exact two-index formula

\[
\boxed{
(-1)^m\Delta^m A_k(x)
=2x^k\sum_{\rho/\pm}
\frac{v_\rho^{m+1}}
{(v_\rho+x)^{k+m+1}}
>0.
}
\tag{9}
\]

This is the compact beta-lattice version of the criterion.

## 5. Why this point is operationally different from a zero-height detector

At the center `lambda=-x`,

\[
u_0=x^{-1/2},
\qquad
s_0=\frac12+u_0>1.
\]

Using

\[
\frac{\xi'}{\xi}(s)
=
\frac1s+\frac1{s-1}
-\frac12\log\pi
+\frac12\psi(s/2)
-\sum_{n\ge2}\frac{\Lambda(n)}{n^s},
\tag{10}
\]
all derivatives of the prime part are absolutely convergent at `s=s0`:

\[
\frac{d^r}{ds^r}
\left(-\sum_{n\ge2}\frac{\Lambda(n)}{n^s}\right)
=(-1)^{r+1}
\sum_{n\ge2}
\frac{\Lambda(n)(\log n)^r}{n^s}.
\tag{11}
\]

Moreover

\[
\frac{d}{d\lambda}
=\frac{u^3}{2}\frac{d}{du}
=\frac{u^3}{2}\frac{d}{ds}.
\tag{12}
\]

Thus every finite `A_k(x)` and every finite difference in (8) is, in principle, a finite combination of:

- elementary rational terms;
- polygamma values at a real positive argument;
- absolutely convergent, **nonoscillatory** prime sums.

There is no unknown zero ordinate and no factor `cos(Y log p)` in this coordinate.

## 6. What this does not solve

The theorem is an exact reformulation, not a proof of RH. The hard step is now:

\[
\boxed{
\text{prove the full complete-monotonicity lattice (8)
from the real Euler-product data (10)--(12).}
}
\]

A fixed finite prefix cannot by itself settle RH; sufficiently remote off-line poles perturb every fixed finite jet only weakly. The advantage of the coordinate is not finite verification. It is that the entire infinite forcing problem has been moved into an absolutely convergent real arithmetic domain.

## 7. Prior-art boundary

Broad Hausdorff/Stieltjes moment criteria for RH were already public before this note:

- Armando Luis Francisco, *Complete Monotonicity of Cumulant Coefficients and the Riemann Hypothesis: An Equivalence and Computational Verification*, Zenodo 19490547 (2026-04-12).
- Blaize Rouyea and Corey Bourgeois, 2026 moment/Hausdorff/trace criteria for descended `xi` coordinates.

Those works preclude any claim that “RH iff a Hausdorff moment sequence” is new. The useful specialization here is the direct reciprocal-square resolvent centered at an arbitrary `s0>1`, exposing the beta lattice as derivatives of `xi'/xi` at a point where the Euler product and all differentiated von-Mangoldt sums converge absolutely.