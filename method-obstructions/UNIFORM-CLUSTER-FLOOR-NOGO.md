# No positive cluster floor uniform in partner count — terminal target falsified

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** new adjudication theorem/no-go for the generic Epoch-32 cluster family.

## 1. Source target being adjudicated

Epoch 32 ended with `DELIV8`: seek a constant lower bound, uniform in partner count and arrangement, on the magnitude of the most negative J-Gram/defect-cone eigenvalue relative to an isolated maximal quartet, in the regime `aL>=4`.

Numerical searches through `m=32` suggested a floor of order `10^-2`.

The uniform-in-`m` statement is false.

## 2. Defect operator

On

\[
\mathcal H=L^2([-L,L]),
\]

write a quartet feature pair as

\[
c_{b,\xi}(u)=\cosh(bu)e^{i\xi u},
\qquad
s_{b,\xi}(u)=\sinh(bu)e^{i\xi u}.
\]

The cluster defect operator is

\[
Q=2\sum_j
\left(c_j\otimes c_j^*-s_j\otimes s_j^*\right).
\tag{1}
\]

For a target quartet of displacement `a`, its isolated odd eigenvector is

\[
s_0(u)=\sinh(au)
\]

with isolated negative eigenvalue

\[
\lambda_{\rm iso}
=-\left(\frac{\sinh(2aL)}a-2L\right).
\tag{2}
\]

## 3. Density lemma

Fix any `r>0`. The linear span of

\[
\{e^{i\xi u}:|\xi|<r\}
\]

is dense in `L^2([-L,L])`.

Indeed, if `g` is orthogonal to every such exponential, then the Fourier transform of the compactly supported function `g 1_[-L,L]` is an entire function vanishing on the open interval `(-r,r)`. By the identity theorem it vanishes identically, so `g=0`.

Therefore for every `delta>0` there are finitely many frequencies `|xi_j|<r` and coefficients `alpha_j` such that

\[
\left\|s_0-\sum_j\alpha_j e^{i\xi_j u}\right\|<\delta.
\tag{3}
\]

## 4. Near-line partners turn the approximating span into positive background

As `b -> 0+`,

\[
c_{b,\xi}\to e^{i\xi u}
\]

in `L^2`, while

\[
\|s_{b,\xi}\|=O(b).
\tag{4}
\]

Choose finitely many tiny-`b` partners near the frequencies in (3). Repeating them with sufficiently large multiplicities makes the positive frame

\[
2\sum c_j\otimes c_j^*
\]

arbitrarily strong on the finite-dimensional approximating subspace. Simultaneously choose `b` small enough that the total partner negative operator

\[
2\sum s_j\otimes s_j^*
\]

has arbitrarily small operator norm.

Decompose

\[
s_0=p+q,
\qquad p\in C,
\qquad \|q\|<\delta,
\]

where `C` is the approximating positive span. Once the positive frame dominates the target rank-one negative term on `C`, the only remaining target negativity is controlled by the residual `q`; hence for arbitrary `epsilon>0` the construction can be chosen so that

\[
Q\ge-\epsilon I.
\tag{5}
\]

## 5. Negative spectrum nevertheless survives

For every finite construction the positive feature span is finite-dimensional. Choose

\[
\phi=s_0-P_{\mathrm{span}\{c_j\}}s_0.
\]

For generic parameters this is nonzero. Then all positive feature inner products vanish while the target negative inner product does not, so

\[
\langle Q\phi,\phi\rangle<0.
\]

Thus

\[
\boxed{-\epsilon<\lambda_{\min}(Q)<0.}
\tag{6}
\]

If exact repetition is undesirable, perturb repeated partner parameters into distinct nearby values. Finite-rank operator spectra depend continuously on the parameters; the strict inequalities survive sufficiently small perturbations.

## 6. The theorem

> **Theorem (no uniform cluster floor).** Fix `a,L,r>0`. In the unrestricted finite-multiset cluster family containing a target quartet of displacement `a` and arbitrarily many partner quartets with displacements in `(0,a]` and vertical offsets in `[-r,r]`,
> \[
> \inf_Q
> \frac{|\lambda_{\min}(Q)|}{|\lambda_{\rm iso}(a,L)|}=0.
> \]
> This remains true for `aL>=4`.

Therefore no positive constant such as `10^-2` can be uniform in the partner count and arrangement in the generic ambient family.

## 7. Deterministic falsifier inside the source's certificate regime

The companion source script evaluates the exact finite J-Gram for

\[
a=0.1,\quad L=40,\quad aL=4,
\qquad |\xi|\le0.05,\quad Lr=2,
\]

with 32 near-line partner locations and displacement `b=10^-6`.

It reports the relative floor:

```text
multiplicity   relative floor
1              9.2588797e-1
10             4.8710980e-1
100            2.2281108e-1
1000           1.8619018e-2
10000          7.2931531e-3
```

Thus the proposed `1e-2` terminal target is already numerically violated without leaving `aL=4`, `Lr=2`.

This computation is a falsifier/illustration; the theorem above does not depend on the floating-point experiment.

## 8. What replaces DELIV8

The correct quantity is not a constant floor. It is a complexity-dependent floor

\[
\delta_m(aL,Lr,\text{separation},\text{multiplicity},\ldots).
\]

The next analytic question is its **decay rate under zeta-compatible restrictions**.

If local zeta complexity is `m=O(log Y)` and one can prove

\[
\delta_m\gtrsim m^{-p},
\]

then the loss is only polylogarithmic and can potentially be absorbed by increasing support. If admissible clusters allow exponential-in-`m` decay, then a polylog-prime-range certificate is in much worse shape.

This is the new local frontier.
