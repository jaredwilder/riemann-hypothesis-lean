# Fejer support-scan compression for arbitrary finite co-maximal clusters

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact harmonic-analysis compression lemma plus boundary-layer corollary. **RH remains open.**

## 1. Why this theorem is needed

`UNIFORM-FINITE-JET-FLOOR.md` closes arbitrary packet complexity inside a fixed dimensionless vertical cell. A different problem occurs when the same finite cluster has large dimensionless phase spread `X=xi L`.

The present theorem shows that a positive finite packet distribution cannot cancel at **every** one of finitely many support multiples. The natural complexity is not the raw packet count but the inverse concentration

\[
\boxed{m_{\rm eff}:=\frac1{\sum_j w_j^2}.}
\]

The underlying Fejer-kernel argument is classical. The specialization to the co-maximal quartet boundary operator is the point of this note.

## 2. Positive phase-scan lemma

Let

\[
\nu=\sum_{j=1}^m w_j\delta_{\xi_j},
\qquad
w_j>0,
\qquad
\sum_jw_j=1,
\]
with `m` distinct support points. Fix a base support `L_0>0` and define

\[
z_j=e^{2i\xi_jL_0},
\qquad
S_q=\sum_{j=1}^m w_jz_j^q.
\]

For an integer `N>=1`, the Fejer kernel identity gives

\[
1+2\sum_{q=1}^N
\left(1-\frac q{N+1}\right)|S_q|^2
=
\sum_{j,k}w_jw_k
F_N(\theta_j-\theta_k),
\tag{1}
\]
where `z_j=e^(i theta_j)` and

\[
F_N(\theta)
=\sum_{|q|\le N}
\left(1-\frac{|q|}{N+1}\right)e^{iq\theta}
=\frac1{N+1}
\left(\frac{\sin((N+1)\theta/2)}{\sin(\theta/2)}\right)^2
\ge0.
\]

Since every `F_N(theta_j-theta_k)>=0`, discarding all off-diagonal terms gives

\[
\sum_{j,k}w_jw_kF_N(\theta_j-\theta_k)
\ge (N+1)\sum_jw_j^2.
\tag{2}
\]

Let

\[
M_N=\max_{1\le q\le N}|S_q|.
\]

Since

\[
2\sum_{q=1}^N\left(1-\frac q{N+1}\right)=N,
\]
(1)--(2) imply the exact general inequality

\[
\boxed{
M_N^2
\ge
\frac{(N+1)\sum_jw_j^2-1}{N}.
}
\tag{3}
\]

Equivalently, writing

\[
m_{\rm eff}=\frac1{\sum_jw_j^2},
\]
we have

\[
M_N^2\ge\frac{N+1-m_{\rm eff}}{Nm_{\rm eff}}
\]
whenever the numerator is positive.

Choose any integer

\[
N\ge2m_{\rm eff}-1.
\]
Then

\[
\boxed{
\max_{1\le q\le N}|S_q|
\ge\frac1{\sqrt N}
\ge\frac1{\sqrt{2m_{\rm eff}}}
}
\tag{4}
\]
up to the harmless integer rounding in the final inequality.

For equal weights `w_j=1/m`, `m_eff=m`; taking `N=2m-1` recovers

\[
\max_{1\le q\le2m-1}|S_q|
\ge\frac1{\sqrt{2m-1}}.
\]

Thus a cluster with one dominant packet and many negligible partners behaves like a small effective cluster rather than a large raw-cardinality cluster.

## 3. Boundary-layer form with physical detuning

Let the common horizontal displacement be `a>0`. After a common vertical translation, write

\[
\eta_j=\frac{\xi_j}{a},
\qquad
|\eta_j|\le B.
\]

At support `L_q=qL_0`, put `A_q=aL_q`. In the large-`A_q` boundary layer, the normalized right-left block of the co-maximal signed defect tends to twice the Hankel operator with kernel

\[
\boxed{e^{-(u+v)}F_q(u+v),}
\tag{5}
\]
where

\[
F_q(s)
=\sum_{j=1}^mw_jz_j^q e^{-i\eta_js}.
\tag{6}
\]

In particular

\[
F_q(0)=S_q,
\qquad
|F_q'(s)|\le B.
\tag{7}
\]

This is the physical-detuning version of the endpoint phase law. The dimensionless phase may spread with `q`, while the boundary-layer profile depends only on the fixed ratios `xi_j/a`.

## 4. A scalar test gives a quantitative operator floor

Let `s_q=|S_q|` and rotate by its phase. Choose

\[
h=\min\left\{\frac12,\frac{s_q}{4B}\right\}
\]
when `B>0`, with `h=1/2` when `B=0`. On the square `0<=u,v<=h`, (7) gives

\[
\Re\left(e^{-i\arg S_q}F_q(u+v)\right)
\ge\frac{s_q}{2}.
\]

Test the Hankel block on the normalized indicator

\[
f_h=h^{-1/2}{\bf1}_{[0,h]}.
\]

Then

\[
\left|\langle H_{F_q}f_h,f_h\rangle\right|
\ge
\frac12 e^{-2h}s_qh.
\]

Since `h<=1/2`, a convenient uniform consequence is

\[
\boxed{
\|2H_{F_q}\|_{op}
\ge
\frac{1}{4e(1+B)}s_q^2.
}
\tag{8}
\]

The constant is deliberately nonoptimized.

Combining (4) and (8), for at least one

\[
1\le q\le N,
\qquad N=\lceil2m_{\rm eff}-1\rceil,
\]
we obtain the asymptotic boundary-layer floor

\[
\boxed{
\|2H_{F_q}\|_{op}
\gg
\frac{1}{(1+B)m_{\rm eff}}.
}
\tag{9}
\]

The full self-adjoint co-maximal operator has off-diagonal endpoint blocks `2H_(F_q)` and its adjoint, so its normalized negative eigenvalue has the same leading magnitude. Hence, after taking the base support large enough that the boundary-layer error is smaller than half the right side of (9), one of the first `O(m_eff)` support multiples satisfies

\[
\boxed{
\frac{|\lambda_{\min}(Q_{A_q,\nu})|}
{|\lambda_{\rm iso}(A_q)|}
\gg
\frac1{(1+B)m_{\rm eff}}.
}
\tag{10}
\]

## 5. Finite support-scan theorem

> **Theorem (effective support-scan compression).** Fix a finite positive co-maximal cluster whose physical detunings, after recentering, satisfy `|xi_j|<=Ba`, and let `m_eff=(sum_j w_j^2)^(-1)`. For every sufficiently large base support `L_0`, among the first `O(m_eff)` support multiples there is one support retaining a relative negative defect floor of order at least `1/((1+B)m_eff)`.

No separation assumption on the ordinates is required.

Thus

\[
\boxed{
\text{arbitrary positive phases}
\longrightarrow
\text{scan only }O(m_{\rm eff})\text{ support scales}.
}
\]

Raw packet count is the worst-case specialization `m_eff<=m`.

## 6. Zeta-window calibration

The unconditional Riemann--von Mangoldt formula gives, in every fixed physical-height interval, a local zero count

\[
m(Y)=O(\log Y)
\]
when multiplicity is counted. Therefore `m_eff(Y)=O(log Y)` as well, and an adversarial co-maximal cluster in such a fixed window requires at most

\[
O(\log Y)
\]
support scales in this worst-case scan.

If the base support is chosen at the repaired isolated scale `L_0=O_a(log log Y)`, the largest scanned support is

\[
O_a(\log Y\,\log\log Y).
\]

A compact-support explicit-formula implementation would therefore use primes only up to

\[
\exp(O_a(\log Y\,\log\log Y))
=Y^{O_a(\log\log Y)}.
\]

This is much more expensive than the fixed-cell polylogarithmic regime, but it is still a **finite worst-case local compression**, not an infinite moment hierarchy.

The statement above is local. It still requires the separately adjudicated legal-background bound and control of off-window/far-sector contributions before becoming a full arithmetic exclusion theorem.

## 7. Prior-art boundary

Fejer positivity and power-sum scanning are classical. Turan's power-sum method is a close parent technique in zeta zero detection. The claim here is not novelty of the harmonic-analysis lemma; it is the exact way positive phase scanning interacts with the co-maximal quartet boundary operator and converts an infinite cancellation concern into a finite support battery.