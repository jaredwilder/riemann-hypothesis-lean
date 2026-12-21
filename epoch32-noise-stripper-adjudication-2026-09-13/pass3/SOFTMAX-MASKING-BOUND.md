# Exact softmax/Rayleigh bound for cluster masking

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** third-adjudication theorem extracted from the corrected quartet/J-Gram mechanics.

## 1. Setup

Work on `L^2([-L,L])`. Let the target quartet have horizontal displacement `a>0` and be tuned to vertical offset zero. Define

\[
c_{b,\xi}(u)=\cosh(bu)e^{i\xi u},
\qquad
s_{b,\xi}(u)=\sinh(bu)e^{i\xi u}.
\]

The raw quartet-cluster operator is

\[
Q_L=2\sum_{j=0}^{m}
\left(c_{b_j,\xi_j}\otimes c_{b_j,\xi_j}^*
-s_{b_j,\xi_j}\otimes s_{b_j,\xi_j}^*\right),
\]

with target `(b_0,xi_0)=(a,0)` and partners `0<=b_j<=a`.

Set

\[
S_a(L)=\|s_{a,0}\|^2
=\frac{\sinh(2aL)}{2a}-L.
\]

The isolated target negative eigenvalue is `-2S_a(L)` in this normalization.

## 2. A detuning-independent overlap envelope

For a partner displacement `b<=a`,

\[
|\langle s_{a,0},c_{b,\xi}\rangle|
\le
2\int_0^L\sinh(au)\cosh(bu)\,du
=:P_{a,b}(L).
\]

Product-to-sum gives the exact envelope

\[
\boxed{
P_{a,b}(L)
=
\frac{\cosh((a+b)L)-1}{a+b}
+
\frac{\cosh((a-b)L)-1}{a-b},
}
\]

where the second term is interpreted by continuity as `0` at `b=a`.

Define

\[
\boxed{
\Theta_L
=
\sum_{j=1}^{m}
\left(\frac{P_{a,b_j}(L)}{S_a(L)}\right)^2.
}
\]

## 3. Exact Rayleigh theorem

Test `Q_L` on the target odd vector `s_{a,0}`.

The target positive feature is even, so

\[
\langle s_{a,0},c_{a,0}\rangle=0.
\]

The target negative feature contributes `-2S_a(L)^2`. Every partner negative term is nonpositive and may be discarded when taking an upper bound, while each partner positive term is at most `2P_(a,b_j)^2`.

Hence

\[
\frac{\langle Q_Ls_{a,0},s_{a,0}\rangle}{S_a(L)}
\le
-2S_a(L)+\frac{2}{S_a(L)}\sum_jP_{a,b_j}(L)^2.
\]

Therefore

\[
\boxed{
\lambda_{\min}(Q_L)
\le
-2S_a(L)(1-\Theta_L).
}
\tag{1}
\]

Whenever `Theta_L<1`,

\[
\boxed{
\frac{|\lambda_{\min}(Q_L)|}{|\lambda_{\rm iso}(a,L)|}
\ge1-\Theta_L.
}
\tag{2}
\]

This theorem requires no assumption on the vertical detunings `xi_j`; ignoring detuning only makes the estimate more conservative.

## 4. Horizontal-gap asymptotics

For fixed `0<=b<a`,

\[
\frac{P_{a,b}(L)}{S_a(L)}
=
\frac{2a}{a+b}e^{-(a-b)L}(1+o(1)).
\]

The convergence is uniform for `b` in every compact interval `[0,a-eta]` with `eta>0`.

Thus if all partners satisfy

\[
b_j\le a-\eta,
\]

then

\[
\boxed{
\Theta_L
\le(4+o(1))m e^{-2\eta L}.
}
\tag{3}
\]

Consequently, for a fixed finite cluster with a unique maximal horizontal displacement `a`,

\[
\boxed{
\frac{|\lambda_{\min}(Q_L)|}{|\lambda_{\rm iso}(a,L)|}
\ge1-o(1)
\qquad(L\to\infty).
}
\tag{4}
\]

The maximal quartet asymptotically recovers its isolated negative strength.

## 5. Complexity cost

Equation (3) says a fixed displacement gap `eta` can be overcome only by local complexity exponential in `eta L`.

To retain a relative floor at least `1-epsilon`, it is asymptotically sufficient that

\[
L\ge
\frac{\log(4m/\epsilon)+o(1)}{2\eta}.
\]

Thus the generic no-uniform-floor theorem and this positive theorem are complementary:

- no constant is uniform over arbitrarily large `m` at fixed `L`;
- for fixed `m` and positive horizontal gap, masking disappears exponentially fast as `L` grows.

## 6. Genuine hard regime

If `b=a`, the envelope ratio satisfies

\[
P_{a,a}(L)/S_a(L)\to1.
\]

So this Rayleigh theorem deliberately does **not** resolve co-maximal or near-co-maximal quartets. That is precisely the local geometry that remains after the third adjudication.
