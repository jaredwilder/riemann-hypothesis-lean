# Tomography-to-masking bridge: cluster conditioning is an exponential horizontal moment

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** third-adjudication synthesis connecting the Epoch-31 horizontal tomograph to Epoch-32 cluster conditioning.

## 1. From the Rayleigh bound to a horizontal soft maximum

For target displacement `a` and partner displacements `b_j<a`, the exact Pass-3 Rayleigh budget satisfies asymptotically

\[
\Theta_L
\le
(4+o(1))
\sum_j e^{-2(a-b_j)L}
=
(4+o(1))e^{-2aL}\sum_j e^{2Lb_j}.
\tag{1}
\]

Thus masking is governed by an exponentially tilted horizontal moment: a soft maximum of the partners' distances from the critical line.

## 2. Symmetric horizontal divisor

Let the local partner horizontal divisor, centered at the critical line, be

\[
\mu=\sum_j(\delta_{b_j}+\delta_{-b_j}).
\]

Then

\[
\sum_j e^{2Lb_j}
\le
\int_{\mathbb R}\cosh(2Lx)\,d\mu(x).
\tag{2}
\]

Combining (1) and (2),

\[
\boxed{
\Theta_L
\le
(4+o(1))e^{-2aL}
\int\cosh(2Lx)\,d\mu(x).
}
\tag{3}
\]

The cluster-conditioning problem is therefore a horizontal exponential-moment problem.

## 3. The same quantity is encoded by the Littlewood tomograph

Define the moving-edge potential

\[
H(t)=\int(x-t)_+\,d\mu(x).
\]

Epoch 31 proved that this potential reconstructs the horizontal divisor and evaluates every even convex additive statistic.

Apply that calculus to

\[
\phi(x)=\cosh(2Lx)-1.
\]

Since `phi` is even, convex, `phi(0)=phi'(0)=0`, and

\[
\phi''(t)=4L^2\cosh(2Lt),
\]

reflection symmetry gives

\[
\boxed{
\int(\cosh(2Lx)-1)\,d\mu(x)
=8L^2\int_0^\infty H(t)\cosh(2Lt)\,dt.
}
\tag{4}
\]

Hence

\[
\boxed{
\int\cosh(2Lx)\,d\mu(x)
=
\mu(\mathbb R)
+8L^2\int_0^\infty H(t)\cosh(2Lt)\,dt.
}
\tag{5}
\]

Equations (3) and (5) are the bridge:

> **The Epoch-32 masking budget is controlled by an exponentially weighted functional of the Epoch-31 Littlewood tomograph.**

This is not another equivalent RH coordinate. It identifies which horizontal statistic the noise-stripper actually needs controlled.

## 4. Why global zero density is still insufficient

A global zero-density estimate of the form

\[
N(1/2+\delta,T)
\ll T\log T\,e^{-c\delta\log T}
\]

controls global exponential horizontal moments for tilts `lambda<c log T`. Indeed layer-cake integration gives, schematically,

\[
\sum_{0<\gamma\le T}e^{\lambda|\beta-1/2|}
\ll
N(T)
\left(1+\frac{\lambda}{c\log T-\lambda}\right).
\]

At the stripper scale `lambda=2L=O(log log T)`, this is comfortably inside the global density radius.

But cluster masking is **local in height**. A global `O(T log T)` exponential moment can still hide one adversarial unit-height window. Therefore the missing arithmetic input is sharper:

\[
\boxed{
\text{a local exponentially tilted horizontal-moment bound,}
}
\]

or a rigidity principle that forbids near-co-maximal horizontal crowding directly.

## 5. KBK consequence

The Epoch-31 and Epoch-32 programs are not separate anymore:

\[
\text{Littlewood tomography}
\longrightarrow
\text{exponential horizontal moment}
\longrightarrow
\text{cluster masking budget}
\longrightarrow
\text{Weil negative-direction exposure}.
\]

The remaining gap is arithmetic control of that exponential moment **locally in ordinate**, plus the independent global tail/compression problem.
