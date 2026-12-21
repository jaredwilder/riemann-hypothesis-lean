# Exact finite-prime nullspace stripper in the adaptive Euler trace

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** unconditional finite-dimensional annihilation theorem plus exponentially small prime-tail bound. **RH remains open.**

## 1. Exact adaptive prime filters

For a real Euler center

\[
c>\frac12,
\]
the adaptive Chebyshev trace has, for every `n>=1`, prime contribution

\[
C_n^{\rm prime}(c)
=-\frac c2(-1)^n
\sum_{m\ge2}
\frac{\Lambda(m)}{m^{c+1/2}}
L_n^{(-1)}(2c\log m).
\tag{1}
\]

Fix a starting order `n` and a block length `J>=0`.

## 2. Active-prime Laguerre matrix

Choose a finite prime-power set

\[
\mathcal S_X
=
\{m\le X:\Lambda(m)>0\}
\]
and put

\[
M=|\mathcal S_X|.
\]

Define the `M x (J+1)` matrix

\[
\boxed{
V_{m,j}(c,n)
:=(-1)^{n+j}
L_{n+j}^{(-1)}(2c\log m),
\qquad
m\in\mathcal S_X,
\quad 0\le j\le J.
}
\tag{2}
\]

If

\[
J\ge M,
\]
then by rank-nullity

\[
\boxed{
\dim\ker V\ge J+1-M\ge1.
}
\tag{3}
\]

Take any nonzero vector

\[
d=(d_0,\ldots,d_J)\in\ker V.
\]

Then for every active prime power `m<=X`,

\[
\boxed{
\sum_{j=0}^J
 d_j(-1)^{n+j}
L_{n+j}^{(-1)}(2c\log m)=0.
}
\tag{4}
\]

Substituting (4) into (1) gives the exact cancellation

\[
\boxed{
\sum_{j=0}^Jd_j C_{n+j}^{\rm prime}(c)
= -\frac c2
\sum_{m>X}\frac{\Lambda(m)}{m^{c+1/2}}
\sum_{j=0}^Jd_j(-1)^{n+j}
L_{n+j}^{(-1)}(2c\log m).
}
\tag{5}
\]

Thus every prime power below `X` has been removed **algebraically**, not estimated.

## 3. Put the cutoff beyond the Laguerre turning point for the whole block

Set

\[
\tau_+:=\frac{n+J}{c}.
\]

Choose

\[
\boxed{Q>2\tau_+,\qquad X=e^Q.}
\tag{6}
\]

For every order in the block,

\[
\frac{n+j}{c}\le\tau_+.
\]

The exact Cauchy estimate of `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md` therefore places every `m>X` uniformly in the exterior Laguerre regime.

There exist constants

\[
\kappa=\kappa(Q,\tau_+)>0,
\qquad
\alpha=\alpha(Q,\tau_+)>0,
\]
such that, for all sufficiently large `c`, all `0<=j<=J`, and all `m>X`,

\[
\boxed{
 m^{-c}
\left|L_{n+j}^{(-1)}(2c\log m)\right|
\le
 e^{-\kappa c}
 e^{-\alpha c(\log m-Q)}.
}
\tag{7}
\]

The constants are explicit from the saddle radius at `Q`.

## 4. Uniform tail after nullspace normalization

Normalize

\[
\boxed{\|d\|_1=\sum_{j=0}^J|d_j|=1.}
\tag{8}
\]

Then (5), (7), and `Lambda(m)<=log m` imply

\[
\left|
\sum_{j=0}^Jd_j C_{n+j}^{\rm prime}(c)
\right|
\le
\frac c2 e^{-\kappa c}
\sum_{m>X}
\frac{\Lambda(m)}{m^{1/2}}
 e^{-\alpha c(\log m-Q)}.
\]

The remaining elementary Dirichlet tail is polynomially bounded in `c` after extracting the fixed factor `X`, hence

\[
\boxed{
\sum_{j=0}^Jd_j C_{n+j}^{\rm prime}(c)
=O_{Q,\tau_+}\!\left(
\operatorname{poly}(c)e^{-\kappa c}
\right).
}
\tag{9}
\]

No zero-density theorem, RH assumption, or unknown zero ordinate enters this estimate.

## 5. Completed trace identity

Write

\[
C_n(c)=C_n^{\rm arch}(c)+C_n^{\rm prime}(c),
\]
where the archimedean part is obtained explicitly from

\[
\frac1s+\frac1{s-1}
-\frac12\log\pi
+\frac12\psi(s/2)
\]
inside the generating function of `ADAPTIVE-EULER-CHEBYSHEV-TRACE.md`.

For every normalized nullspace vector satisfying (3), (6), and (8),

\[
\boxed{
\sum_{j=0}^Jd_j C_{n+j}(c)
=
\sum_{j=0}^Jd_j C_{n+j}^{\rm arch}(c)
+O\!\left(\operatorname{poly}(c)e^{-\kappa c}\right).
}
\tag{10}
\]

Equation (10) is an unconditional prime-stripping identity: all arithmetically active prime powers are killed exactly and the inactive tail is exponentially small.

## 6. Polynomial interpretation

Define

\[
Q_d(x)
=\sum_{j=0}^J
 d_j(-1)^{n+j}L_{n+j}^{(-1)}(x).
\]

Then (4) is simply

\[
\boxed{
Q_d(2c\log m)=0
\qquad(m\in\mathcal S_X).
}
\tag{11}
\]

So the null channel is a generalized-Laguerre polynomial combination with prescribed zeros at the finite active prime-power nodes.

This makes the construction completely deterministic: enumerate prime powers to `X`, form the finite matrix (2), and compute any nullspace basis.

## 7. What remains: signal survival

The theorem does **not** prove RH. A hypothetical off-line zero contributes a geometric pole mode across the order block. If its disk location is `r_rho`, its leading block vector is proportional to

\[
\boxed{
(1,r_\rho^{-1},r_\rho^{-2},\ldots,r_\rho^{-J}).
}
\tag{12}
\]

After prime stripping, its response is controlled by

\[
\boxed{
D_d(r_\rho^{-1})
:=\sum_{j=0}^Jd_j r_\rho^{-j}.
}
\tag{13}
\]

The exact next question is therefore:

\[
\boxed{
\text{Can one choose }d\in\ker V
\text{ with }\|d\|_1=1
\text{ and a quantitative lower bound on }
|D_d(r_\rho^{-1})|?
}
\tag{14}
\]

Other zero contributions must then be controlled as well.

This is a finite-dimensional, explicit replacement for the vague phrase "prove prime cancellation." The active-prime noise has been removed exactly; the frontier is now the geometric angle between the hypothetical pole mode and the finite Laguerre prime span.