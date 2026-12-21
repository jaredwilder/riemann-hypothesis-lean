# Exact dilation and coalescence safety for RH quartet clusters

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact operator theorem extracted from the adjudicated Epoch-32 quartet model. **RH remains open.**

## 1. Cluster operator

On `H_L = L^2([-L,L])`, define

\[
c_{b,\xi}(u)=\cosh(bu)e^{i\xi u},\qquad
s_{b,\xi}(u)=\sinh(bu)e^{i\xi u},
\]

and the raw quartet packet

\[
T_{b,\xi}^{(L)}
=2\bigl(c_{b,\xi}\otimes c_{b,\xi}^*
-s_{b,\xi}\otimes s_{b,\xi}^*\bigr).
\]

For a finite cluster `theta_j=(b_j,xi_j)`, let

\[
Q_L=\sum_{j=1}^mT_{b_j,\xi_j}^{(L)}.
\]

The isolated packet at `(a,0)` has the exact odd negative eigenvalue

\[
\lambda_{\rm iso}(a,L)
=-2S_a(L),\qquad
S_a(L)=\frac{\sinh(2aL)}{2a}-L.
\]

## 2. Exact dilation law

Let

\[
(U_Lf)(x)=\sqrt L\,f(Lx),\qquad x\in[-1,1].
\]

Then `U_L : H_L -> L^2([-1,1])` is unitary. Put the dimensionless parameters

\[
A=aL,\qquad B_j=b_jL,\qquad X_j=\xi_jL.
\]

Direct substitution gives

\[
U_Lc_{b,\xi}=\sqrt L\,c_{B,X}^{(1)},\qquad
U_Ls_{b,\xi}=\sqrt L\,s_{B,X}^{(1)},
\]

hence

\[
\boxed{
U_LQ_LU_L^{-1}=LQ_1(B_1,X_1;\ldots;B_m,X_m).
}
\]

Therefore every nonzero eigenvalue scales by `L`, and every relative masking ratio is **exactly a function of dimensionless coordinates**:

\[
\boxed{
\frac{|\lambda_{\min}(Q_L)|}{|\lambda_{\rm iso}(a,L)|}
=
\Phi(A;B_1,X_1,\ldots,B_m,X_m).
}
\]

This is not an asymptotic statement. It identifies the natural cluster variables as `aL`, `(a-b_j)L`, and `xi_j L`.

## 3. Quantitative coalescence theorem

Fix a target `(a,0)` with `a>0`. Let

\[
A_a(L)=\|c_{a,0}\|^2
=L+\frac{\sinh(2aL)}{2a}.
\]

For `0<=b<=a`, set

\[
d((b,\xi),(a,0)):=|a-b|+|\xi|.
\]

Along the straight parameter path from `(a,0)` to `(b,xi)`, differentiation of the rank-one packet gives

\[
\left\|\frac{d}{dt}T_{b_t,\xi_t}^{(L)}\right\|
\le
8L A_a(L)\bigl(|\dot b_t|+|\dot\xi_t|\bigr).
\]

Consequently

\[
\boxed{
\|T_{b,\xi}^{(L)}-T_{a,0}^{(L)}\|
\le8LA_a(L)\bigl(|a-b|+|\xi|\bigr).
}
\tag{1}
\]

Now suppose `m` packets obey

\[
|a-b_j|+|\xi_j|\le\delta.
\]

Then

\[
\left\|Q_L-mT_{a,0}^{(L)}\right\|
\le8mLA_a(L)\delta.
\]

Weyl's eigenvalue perturbation inequality and

\[
\lambda_{\min}(mT_{a,0}^{(L)})=-2mS_a(L)
\]

give

\[
\boxed{
|\lambda_{\min}(Q_L)|
\ge
2mS_a(L)
\left(1-
4L\frac{A_a(L)}{S_a(L)}\delta
\right)
}
\tag{2}
\]

whenever the bracket is positive.

In particular, for fixed `aL`, sufficiently tight coalescence gives a negative mode whose magnitude grows linearly with the packet multiplicity.

## 4. Exact coalescence limit

If for each `j`

\[
(b_j^{(n)},\xi_j^{(n)})\to(a,0),
\]

then by (1)

\[
Q_L^{(n)}\to mT_{a,0}^{(L)}
\]

in operator norm. Therefore

\[
\boxed{
\lambda_{\min}(Q_L^{(n)})
\to
m\lambda_{\rm iso}(a,L)<0.
}
\tag{3}
\]

So **true packet coalescence strengthens the principal negative defect.**

This is important because the ordinary Gram matrix of the individual packet dictionary simultaneously becomes singular. The Riesz/frame lower bound and the signed extreme eigenvalue are therefore measuring different phenomena.

## 5. Dimensionless safe core

Write `A=aL`. Since

\[
\frac{A_a(L)}{S_a(L)}
=1+
\frac{2}{\sinh(2A)/(2A)-1},
\]

the coefficient in (2) depends only on `A`. For `A>=4` it is already very close to one.

Thus there is an explicit dimensionless coalescent neighborhood

\[
L\delta
<
\frac14\frac{S_a(L)}{A_a(L)}
\]

inside which the principal negative eigenvalue cannot disappear, uniformly in packet count. A half-strength version follows by replacing `1/4` with `1/8`.

The constants here are deliberately crude; the theorem's role is structural. It proves that the dangerous cluster regime is **not** `L delta -> 0`.

## 6. Relation to the Pass-3 fixed-gap theorem

The third adjudication proved the opposite safe regime: if partner horizontal displacements obey a fixed gap

\[
b_j\le a-\eta,
\]

then the masking budget decays like

\[
\Theta_L\lesssim m e^{-2\eta L}.
\]

Combining that result with the present coalescence theorem leaves a much narrower local frontier:

\[
\boxed{
\text{dimensionless resolution-scale crowding:}
\quad
(a-b_j)L=\Theta(1),\quad
\xi_jL=\Theta(1).
}
\]

True coalescence is safe. Fixed positive horizontal gaps are safe asymptotically. The unresolved geometry lives between them.

## 7. What is and is not claimed

This note does **not** prove RH and does not prove that every zeta-compatible cluster is exposable.

It proves an exact renormalization law and an elementary but load-bearing fact: collapse of an ordinary packet Gram/Riesz lower bound under near-duplicate frequencies does **not** imply collapse of the principal signed defect eigenvalue used by the Epoch-32 certificate.
