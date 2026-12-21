# Exact endpoint asymptotic hierarchy and finite-complexity cap

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** asymptotic spectral theorem for fixed bounded co-maximal packet measures. **RH remains open.**

## 1. Setup

Let `nu` be a probability measure supported in a fixed bounded interval `[-R,R]`, with characteristic function

\[
\phi(t)=\widehat\nu(t).
\]

On `L^2([-1,1])`, the dimensionless co-maximal cluster operator has kernel

\[
K_A(x,y)
=e^{A(x-y)}\phi(x-y)
+e^{-A(x-y)}\phi(x-y).
\tag{1}
\]

The isolated negative magnitude is

\[
\Lambda_A
=\frac{\sinh(2A)}A-2
\sim\frac{e^{2A}}{2A}.
\tag{2}
\]

Assume `phi` has a zero of exact order `r>=0` at `t=2`:

\[
\phi(2)=\cdots=\phi^{(r-1)}(2)=0,
\qquad
\phi^{(r)}(2)\ne0,
\tag{3}
\]

with the empty list understood when `r=0`.

Because `phi(-t)=overline{phi(t)}`, the same order occurs at `t=-2`.

## 2. Universal boundary-layer operator

Define on `L^2(0,\infty)` the finite-rank Hankel operator

\[
\boxed{
(H_rf)(u)
=\int_0^\infty
(u+v)^r e^{-(u+v)}f(v)\,dv.
}
\tag{4}
\]

Since

\[
(u+v)^r
=\sum_{k=0}^r\binom rk u^k v^{r-k},
\]
`H_r` has rank at most `r+1`. It is nonzero and self-adjoint with a strictly positive largest singular value `||H_r||`.

Set

\[
\boxed{
\kappa_r=\frac{2}{r!}\|H_r\|>0.
}
\tag{5}
\]

For `r=0`, `H_0=e^{-u}\otimes e^{-u}` and `||H_0||=1/2`, so `kappa_0=1`.

## 3. Boundary-layer scaling

Split `[-1,1]` into its right and left halves. In the right-left block write

\[
x=1-u/A,
\qquad
y=-1+v/A.
\]

The unitary boundary coordinates contribute one factor `1/A` to the transformed kernel. The exponentially large half of (1) becomes

\[
\frac{e^{2A}}A
 e^{-(u+v)}
\phi\!\left(2-\frac{u+v}{A}\right).
\]

By (3),

\[
A^r\phi\!\left(2-\frac{s}{A}\right)
\longrightarrow
\frac{(-1)^r}{r!}\phi^{(r)}(2)s^r.
\tag{6}
\]

Taylor's theorem and the bounded support of `nu` give an integrable dominating function proportional to `s^r e^{-s}`. Therefore the rescaled right-left block converges in Hilbert--Schmidt norm to

\[
\frac{(-1)^r}{r!}\phi^{(r)}(2)H_r.
\]

The opposite left-right block converges to its adjoint. The same-side blocks are exponentially smaller after the `e^{-2A}A^{r+1}` normalization.

Hence

\[
A^{r+1}e^{-2A}Q_A
\]
converges in operator norm, after the endpoint decomposition, to the self-adjoint block operator

\[
\begin{pmatrix}
0&c_rH_r\\
\overline{c_r}H_r&0
\end{pmatrix},
\qquad
c_r=\frac{(-1)^r}{r!}\phi^{(r)}(2).
\tag{7}
\]

Its lowest eigenvalue is

\[
-|c_r|\|H_r\|.
\]

## 4. Exact asymptotic law

Combining (2) and (7) gives

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}
{|\lambda_{\rm iso}(A)|}
\sim
\kappa_r
|\widehat\nu^{(r)}(2)|
A^{-r}
\qquad(A\to\infty).
}
\tag{8}

This strengthens the companion `O(A^-r)` theorem to an asymptotic equivalence whenever the endpoint zero has exact finite order.

For `r=0`, (8) is exactly the leading endpoint phase-moment law

\[
|\lambda_{\min}|/|\lambda_{\rm iso}|
\to|\widehat\nu(2)|.
\]

For `r>=1`, each additional exact endpoint cancellation costs precisely one additional power of `1/A`.

## 5. Every fixed bounded cluster has finite order

Compact support makes `phi` an entire function. Since

\[
\phi(0)=1,
\]
it is not identically zero. Therefore its zero at `t=2`, if any, has finite multiplicity.

Thus every **fixed bounded co-maximal positive packet distribution** belongs to exactly one finite level `r` of the hierarchy (8). It cannot hide the defect faster than every algebraic power of `1/A` unless the packet distribution itself changes with `A`.

## 6. Packet-count cap via Vandermonde

Suppose `nu` is supported on `m` distinct detunings:

\[
\nu=\sum_{j=1}^m w_j\delta_{X_j},
\qquad
w_j>0,
\quad X_j\ne X_k.
\]

If the zero at `t=2` had order at least `m`, then

\[
0=\phi^{(k)}(2)
=i^k\sum_{j=1}^m
w_jX_j^k e^{2iX_j}
\qquad(k=0,\ldots,m-1).
\]

The coefficients

\[
a_j=w_je^{2iX_j}
\]
would lie in the nullspace of the `m x m` Vandermonde matrix `[X_j^k]`. Distinct nodes make that matrix invertible, forcing every `a_j=0`, impossible.

Therefore

\[
\boxed{r\le m-1.}
\tag{9}

So `m` distinct vertical packet locations can cancel at most the first `m-1` endpoint levels.

## 7. Joint width-and-complexity cap

The companion width theorem proves that an order-`r` zero requires

\[
d\ge(r!)^{1/r}\ge r/e,
\]
where `d` is the dimensionless vertical support diameter.

Together with (9),

\[
\boxed{
r\le\min\{m-1,\,e d\}.
}
\tag{10}

This is the local finite-compression law:

> **packet count and vertical width jointly cap the number of defect layers that can be stripped.**

For a cluster with `m=O(1)` distinct packets inside a resolution-scale window `d=O(1)`, the cancellation hierarchy has uniformly bounded depth.

## 8. Explicit binomial family checks the asymptotic scale

For

\[
\widehat\nu_r(t)=\cos^r(\pi t/4),
\]
we have

\[
|\widehat\nu_r^{(r)}(2)|
=r!(\pi/4)^r.
\]

Equation (8) predicts

\[
A^r
\frac{|\lambda_{\min}(Q_{A,\nu_r})|}
{|\lambda_{\rm iso}(A)|}
\longrightarrow
2\|H_r\|(\pi/4)^r.
\tag{11}
\]

The deterministic verifier in this packet shows convergence toward these finite constants for `r=1,2,3,4`.

## 9. Meaning for the RH program

The local co-maximal obstruction is no longer an amorphous many-body condition. It has a finite algebraic depth:

1. form the local vertical detuning distribution;
2. find the multiplicity `r` of its characteristic-function zero at endpoint frequency `2`;
3. the defect survives at exact relative order `A^-r`;
4. `r` is bounded by both packet complexity and vertical width.

The remaining arithmetic question is whether actual zeta-compatible local clusters can realize large `r` or make the first nonzero endpoint derivative anomalously small as the height grows.
