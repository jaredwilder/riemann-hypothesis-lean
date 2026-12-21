# Simultaneous Newman-style collision sites are generically possible under backward heat flow

**Author:** Jared Wilder  
**Date:** 2026-09-12  
**Status:** exact negative-control theorem; **not an RH result by itself**

## 1. Purpose

The Hausdorff characteristic-ray program creates a sharp distinction between:

- one positive threshold collision site, which admits a first-order-neutral Hausdorff slope and cubic witness delay; and
- several distinct simultaneous threshold collision sites, which do not share one neutral slope.

A tempting next move would be to try to prove that a de Bruijn–Newman threshold can have only one collision site from heat-flow geometry alone.

That move is invalid.

The backward heat equation, evenness, and a real-rooted threshold are all compatible with **arbitrarily many distinct simultaneous collision sites**.

---

## 2. General construction

Choose distinct positive numbers

\[
0<a_1<\cdots<a_J
\]

and define the even real-rooted polynomial

\[
\boxed{
P_0(x)=\prod_{j=1}^J (x^2-a_j^2)^2.
}
\tag{1}
\]

Evolve it by

\[
\boxed{
P_t=e^{-tD^2}P_0,
\qquad D=\frac d{dx}.
}
\tag{2}
\]

Because the polynomial has finite degree, the exponential is a finite sum. It satisfies exactly

\[
\boxed{
\partial_tP_t=-\partial_x^2P_t.
}
\tag{3}
\]

At `t=0`, every `+/- a_j` is a double real zero. Thus there are `J` distinct positive simultaneous collision sites.

---

## 3. Local direction of the collision

Fix one site `a=a_j` and write

\[
P_0(x)=(x-a)^2G_a(x),
\qquad G_a(a)\ne0.
\]

For small `t`,

\[
P_t=P_0-tP_0''+O(t^2).
\]

Writing `x=a+h` gives at leading order

\[
G_a(a)h^2-2tG_a(a)=0,
\]

hence

\[
\boxed{h^2=2t+O(t^{3/2}).}
\tag{4}
\]

Therefore:

- for `t>0` small, the double zero splits into two distinct real zeros;
- for `t<0` small, it splits into a nonreal conjugate pair.

This occurs simultaneously at every chosen site.

Thus `t=0` is a local all-real/nonreal transition with as many distinct collision sites as desired.

---

## 4. Global positive-time side

The operator

\[
e^{-tD^2},\qquad t\ge0,
\]

is a classical real-rootedness / hyperbolicity preserver on real polynomials (equivalently one may use the finite Hermite–Poulain/Pólya–Schur characterization on each fixed degree).

Since `P_0` is real-rooted,

\[
\boxed{P_t\text{ is real-rooted for every }t\ge0.}
\tag{5}
\]

Combined with the nonreal splitting for every sufficiently small `t<0`, the polynomial family has exact threshold

\[
\boxed{\Lambda_P=0}
\tag{6}
\]

in the Newman-style sense

\[
P_t\text{ is real-rooted for all }t\ge\Lambda_P,
\]

while nonreal zeros occur immediately below the threshold.

At that threshold there may be arbitrarily many distinct positive collision sites.

---

## 5. Exact two-site rational control

Take

\[
\boxed{P_0(x)=(x^2-1)^2(x^2-4)^2.}
\tag{7}
\]

Then exact differentiation gives

\[
\begin{aligned}
P_t(x)=\;&x^8+(-56t-10)x^6\\
&+(840t^2+300t+33)x^4\\
&+(-3360t^3-1800t^2-396t-40)x^2\\
&+1680t^4+1200t^3+396t^2+80t+16.
\end{aligned}
\tag{8}
\]

Put

\[
P_t(x)=Q_t(x^2).
\]

At the exact rational times

\[
t_+=\frac1{10000},
\qquad
t_-=-\frac1{10000},
\]

Sturm counting gives:

\[
\boxed{
Q_{t_+}\text{ has exactly four positive real roots},
}
\tag{9}
\]

and

\[
\boxed{
Q_{t_-}\text{ has zero real roots}.
}
\tag{10}
\]

Therefore `P_(t_+)` has eight real roots, whereas `P_(t_-)` has no real roots at all.

The verifier supplied beside this note performs these counts over exact rational coefficients.

---

## 6. The no-go theorem

The construction proves:

> **Generic simultaneous-collision no-go.** No argument using only the backward heat equation, real coefficients, evenness, real-rootedness at and above the threshold, canonical finite-product structure, or local square-root collision mechanics can prove that a threshold has a unique positive collision site.

Those properties all hold in the explicit family above, which can have any prescribed finite number of distinct positive simultaneous double-collision sites.

---

## 7. Consequence for the Riemann program

The multi-site Hausdorff minimax theorem therefore cannot be discarded by a generic dynamical slogan such as “the first collision should be unique.”

To establish uniqueness for the actual Riemann heat family, one would need genuinely target-specific input, for example something derived from:

- the special positive Fourier kernel `Phi`;
- the infinite zero-density / spacing structure;
- a Xi-specific global logarithmic-derivative constraint;
- arithmetic information entering through zeta;
- or another invariant unavailable to arbitrary hyperbolic polynomials.

That sharply narrows the live question.

The correct next target is not

\[
\text{heat flow}\Longrightarrow\text{unique collision},
\]

which is false, but rather

\[
\boxed{
\text{Riemann-specific structure}
\Longrightarrow
\text{restriction on simultaneous threshold collisions}.
}
\tag{11}
\]

---

## 8. Literature boundary

The hyperbolicity-preserving role of Hermite–Poulain/Pólya–Schur theory is classical. Polynomial root motion under heat flow is also classical and continues to be actively studied.

The July 2026 four-body de Bruijn-flow work of Mesut Ismail studies one local collision system and explicitly leaves full-lattice back-pressure open; it does not supply a uniqueness theorem for threshold collision sites.

This note does not claim novelty for the underlying hyperbolicity-preserver theory. Its role is as an explicit adversarial negative control for the present Riemann research program.

---

## 9. What is not claimed

This note does **not** claim:

- that the Riemann heat family actually has multiple threshold collision sites;
- that `Lambda>0`;
- RH or its negation;
- that no Xi-specific uniqueness theorem is possible.

It proves that **generic heat-flow geometry cannot provide that uniqueness theorem**.