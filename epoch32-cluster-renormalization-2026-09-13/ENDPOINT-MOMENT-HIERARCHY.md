# Endpoint phase-moment hierarchy for co-maximal quartet masking

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** rigorous operator-norm hierarchy. **RH remains open.**

## 1. Setup

Use the dimensionless co-maximal cluster of the companion endpoint law. Let `nu` be a probability measure supported in `[-R,R]`, and let

\[
\phi(t)=\widehat\nu(t)=\int e^{iXt}\,d\nu(X).
\]

The cluster operator on `L^2([-1,1])` has kernel

\[
\boxed{
K_{A,\nu}(x,y)
=e^{A(x-y)}\phi(x-y)
+e^{-A(x-y)}\phi(x-y).
}
\tag{1}
\]

The isolated negative magnitude is

\[
\Lambda_A
=rac{\sinh(2A)}A-2.
\tag{2}
\]

## 2. Endpoint moments

For every integer `k>=0`,

\[
\phi^{(k)}(2)
=i^k\int X^k e^{2iX}\,d\nu(X).
\]

Define the endpoint phase moments

\[
\boxed{
M_k(\nu)=\int X^k e^{2iX}\,d\nu(X).
}
\tag{3}
\]

The leading law in the companion theorem is simply `M_0=widehat nu(2)`.

Suppose for some integer `r>=1` that

\[
\boxed{
M_0=M_1=\cdots=M_{r-1}=0.
}
\tag{4}
\]

Then `phi` has a zero of order at least `r` at `t=2`. Since `phi(-t)=overline{phi(t)}`, it has the same order of vanishing at `t=-2`.

## 3. Taylor bound

Because `nu` is supported in `[-R,R]`,

\[
|\phi^{(r)}(t)|\le R^r
\qquad(t\in\mathbb R).
\]

Taylor's theorem and (4) give, for `t in [-2,2]`,

\[
|\phi(t)|
\le
\frac{R^r}{r!}|2-t|^r
\]

near the right endpoint, and by reflection

\[
|\phi(t)|
\le
\frac{R^r}{r!}|2+t|^r
\]

for the left endpoint contribution.

## 4. Hilbert--Schmidt estimate

Write the first term of (1) as `K_+`. Then

\[
\|K_+\|_{HS}^2
=
\int_{-1}^1\int_{-1}^1
 e^{2A(x-y)}|\phi(x-y)|^2\,dx\,dy.
\]

Set

\[
u=1-x,\qquad v=1+y.
\]

Then `2-(x-y)=u+v`. Extending the positive integral from `[0,2]^2` to the full quadrant gives

\[
\|K_+\|_{HS}^2
\le
\frac{R^{2r}}{(r!)^2}
 e^{4A}
\int_0^\infty\int_0^\infty
 e^{-2A(u+v)}(u+v)^{2r}\,du\,dv.
\]

Using the sum variable `s=u+v`, whose quadrant slice has length `s`,

\[
\int_0^\infty e^{-2As}s^{2r+1}\,ds
=
\frac{(2r+1)!}{(2A)^{2r+2}}.
\]

Therefore

\[
\boxed{
\|K_+\|_{HS}
\le
\frac{R^r\sqrt{(2r+1)!}}{r!}
\frac{e^{2A}}{(2A)^{r+1}}.
}
\tag{5}
\]

The reflected term `K_-` obeys the identical estimate. Thus

\[
\boxed{
\|Q_{A,\nu}\|
\le
2\frac{R^r\sqrt{(2r+1)!}}{r!}
\frac{e^{2A}}{(2A)^{r+1}}.
}
\tag{6}
\]

## 5. Relative suppression theorem

Since

\[
N_A^2=rac{e^{2A}(1-e^{-4A})}{2A},
\qquad
\Lambda_A=N_A^2-2,
\]

dividing (6) by the isolated defect gives

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}{\Lambda_A}
\le
\frac{2R^r\sqrt{(2r+1)!}}
{r!(2A)^r(1-e^{-4A})}
\frac{N_A^2}{N_A^2-2}.
}
\tag{7}
\]

In particular, for fixed `R` and fixed `r`,

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu})|}{|\lambda_{\rm iso}(A)|}
=O_{R,r}(A^{-r})
\qquad(A\to\infty).
}
\tag{8}
\]

This is an **upper bound on the full signed operator**, not merely on a Schur-complement certificate.

Every additional vanished endpoint phase moment removes another power of `A=aL` from the visible co-maximal defect.

## 6. Explicit positive packet families with arbitrary finite cancellation order

Let `epsilon_1,...,epsilon_r` be independent random signs taking values `+-1` with equal probability, and define

\[
X=\frac\pi4(\epsilon_1+\cdots+\epsilon_r).
\]

Let `nu_r` be the law of `X`. It is the positive discrete probability measure

\[
\boxed{
\nu_r
=
2^{-r}\sum_{k=0}^r
\binom rk
\delta_{(2k-r)\pi/4}.
}
\tag{9}
\]

Its characteristic function is

\[
\boxed{
\widehat\nu_r(t)
=\cos^r\!\left(\frac{\pi t}{4}\right).
}
\tag{10}
\]

At `t=2`, `cos(pi/2)=0`, so (10) has a zero of **exact order `r`**. Therefore the family (9) satisfies

\[
M_0=\cdots=M_{r-1}=0
\]

and its complete signed defect obeys

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A,\nu_r})|}{|\lambda_{\rm iso}(A)|}
=O_r(A^{-r}).
}
\tag{11}
\]

The support diameter is

\[
\boxed{\operatorname{diam}(\operatorname{supp}\nu_r)=\frac{r\pi}{2}.}
\tag{12}
\]

The rational binomial weights can be represented by integer packet multiplicities after multiplying by `2^r`.

## 7. Meaning of the hierarchy

The endpoint phase-moment law turns co-maximal masking into an ordered cancellation problem:

- `M_0 != 0`: defect remains an order-one fraction of isolated strength;
- `M_0=0`: defect can drop to order `A^-1`;
- `M_0=M_1=0`: order `A^-2` is possible;
- ...
- cancellation through order `r-1`: full signed defect is `O(A^-r)`.

So the adversarial cluster does not need to make the ordinary packet frame singular. It must cancel an increasingly long finite jet of the endpoint characteristic function at frequency `2`.

This is a much more structured obstruction than generic "cluster masking."

## 8. Relation to brute-force compression

The hierarchy also gives a compression target. Instead of resolving every member of a dense local cluster individually, one can ask for arithmetic control of the endpoint moments

\[
M_0,M_1,\ldots.
\]

A theorem forbidding high-order simultaneous cancellation of these moments for zeta-compatible local clusters would bound how deeply the defect can be stripped.

Conversely, any proposed local certificate that sees only the first `r-1` endpoint moments can be defeated by the explicit positive family (9) at the abstract operator level.

## 9. Logical boundary

The binomial measures are admissible positive packet measures in the abstract co-maximal operator model. This note does **not** assert that the actual zeta zero set realizes these configurations or multiplicities.

The theorem identifies the exact cancellation mechanism the arithmetic theory would have to forbid or control.
