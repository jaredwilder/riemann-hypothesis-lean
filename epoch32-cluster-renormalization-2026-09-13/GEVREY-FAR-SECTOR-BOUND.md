# Gevrey taper gives analytic far-sector control

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** analytic replacement for the numerical far-detuning experiments of Epoch 32. **RH remains open.**

## 1. Purpose

The adjudicated local quartet machinery controls isolated, fixed-gap, and co-maximal clusters. The raw Epoch-32 run still treated the contribution of vertically remote off-line zeros mainly by numerical tapered-window experiments.

This note closes that specific analytic gap: a fixed-edge Gevrey taper suppresses the entire far vertical sector uniformly, even when a far zero has larger horizontal displacement than the tuned target.

The theorem is a local reduction, not a global RH proof.

## 2. Fixed-edge Gevrey window

Fix an edge width `w>0`. For every `L>2w`, choose an even function `chi_L` such that

- `0<=chi_L<=1`;
- `supp chi_L subset [-L,L]`;
- `chi_L=1` on `[-L+w,L-w]`;
- for every integer `r>=0`,
  \[
  \|\chi_L^{(r)}\|_\infty
  \le C_0(C_1/w)^r(r!)^2,
  \tag{1}
  \]
  with constants independent of `L`.

Such a family is obtained by translating and reflecting a fixed Gevrey-2 transition function. This is standard compact-support Fourier-analysis technology.

For a target horizontal displacement `a in (0,1/2)`, define the odd tapered probe

\[
\psi_{a,L}(u)=\chi_L(u)\sinh(au).
\tag{2}
\]

For an off-line quartet with horizontal displacement `b in [0,1/2]` and vertical detuning `xi`, write

\[
c_{b,\xi}(u)=\cosh(bu)e^{i\xi u},
\qquad
s_{b,\xi}(u)=\sinh(bu)e^{i\xi u}.
\]

The raw quartet operator is

\[
Q_{b,\xi}=2(c_{b,\xi}\otimes c_{b,\xi}^*
-s_{b,\xi}\otimes s_{b,\xi}^*).
\]

## 3. Gevrey Fourier lemma

For every `lambda in [-1,1]`, repeated differentiation and (1) give

\[
\| (\chi_Le^{\lambda\cdot})^{(r)}\|_1
\le
C(1+L)e^{|\lambda|L}D^r(r!)^2,
\tag{3}
\]
with constants depending only on the fixed taper width.

Integration by parts `r` times yields, for real `xi !=0`,

\[
\left|\int\chi_L(u)e^{\lambda u}e^{-i\xi u}\,du\right|
\le
C(1+L)e^{|\lambda|L}
\frac{D^r(r!)^2}{|\xi|^r}.
\]

Optimizing at `r` proportional to `sqrt(|xi|/D)` and using Stirling gives constants `C,c>0`, independent of `L` and `lambda`, such that

\[
\boxed{
\left|\int\chi_L(u)e^{\lambda u}e^{-i\xi u}\,du\right|
\le
C(1+L)e^{|\lambda|L}e^{-c\sqrt{1+|\xi|}}.
}
\tag{4}
\]

Since products of `sinh(au)` with `cosh(bu)` or `sinh(bu)` are linear combinations of exponentials with exponents among `+-a+-b`, (4) implies

\[
\boxed{
|\langle\psi_{a,L},c_{b,\xi}\rangle|
+|\langle\psi_{a,L},s_{b,\xi}\rangle|
\le
C(1+L)e^{(a+b)L}e^{-c\sqrt{1+|\xi|}}.
}
\tag{5}
\]

## 4. The tuned target keeps its exponential strength

Because `chi_L` is even, `psi_(a,L)` is odd. Hence

\[
\langle\psi_{a,L},c_{a,0}\rangle=0.
\]

The target negative overlap is

\[
T_{a,L}
:=\langle\psi_{a,L},s_{a,0}\rangle
=\int_{-L}^{L}\chi_L(u)\sinh^2(au)\,du.
\]

For fixed `a,w>0`, the plateau gives constants `c_(a,w)>0` and `L_(a,w)` such that

\[
\boxed{T_{a,L}\ge c_{a,w}e^{2aL}}
\tag{6}
\]
for all `L>=L_(a,w)`.

Thus the target Rayleigh contribution is at most

\[
-2T_{a,L}^2
\ll -e^{4aL}.
\tag{7}
\]

The fixed-edge taper loses only a constant factor in this exponential signal.

## 5. A single far quartet cannot mask much

When testing the total defect operator on `psi_(a,L)`, every partner negative term helps negativity. For an upper bound on masking we may discard it and keep only

\[
2|\langle\psi_{a,L},c_{b,\xi}\rangle|^2.
\]

By (5)--(6), relative to the tuned target magnitude this is bounded by

\[
\boxed{
R_{b,\xi}(L)
\le
C_{a,w}(1+L)^2
 e^{2(b-a)L}
 e^{-2c\sqrt{1+|\xi|}}.
}
\tag{8}
\]

Since every nontrivial zeta zero has `b<=1/2`, this yields the completely uniform estimate

\[
\boxed{
R_{b,\xi}(L)
\le
C_{a,w}(1+L)^2
 e^{(1-2a)L}
 e^{-2c\sqrt{1+|\xi|}}.
}
\tag{9}
\]

No assumption that the target is globally or locally rightmost is used here.

## 6. Sum the entire far vertical sector

Let the tuned target height be `Y`. The Riemann--von Mangoldt formula gives the classical local counting estimate

\[
N(t+1)-N(t)\ll\log(|t|+3)
\tag{10}
\]
with multiplicity counted.

Group all off-line zero ordinates by unit detuning cells. Equations (9)--(10) give, for `R>=2`,

\[
\frac{\text{total positive masking from }|\gamma-Y|\ge R}
     {\text{tuned target negative magnitude}}
\]
\[
\le
C_{a,w}(1+L)^2e^{(1-2a)L}
\sum_{n\ge R-1}
\log(Y+n+3)e^{-2c\sqrt n}.
\tag{11}
\]

A change of variable `n=u^2` gives the elementary tail bound

\[
\sum_{n\ge R-1}
\log(Y+n+3)e^{-2c\sqrt n}
\le
C_c\,[\log(Y+R+3)+(1+R)](1+R)
 e^{-c\sqrt R}.
\tag{12}
\]

The polynomial factor is intentionally crude; the decisive feature is the `exp(-c sqrt R)` tail.

Hence for every `epsilon>0` there is a constant `C_(a,w)` such that the entire far sector contributes at most `epsilon` times the target defect once

\[
\boxed{
\sqrt R
\ge
C_{a,w}
\bigl(
L+\log\log(Y+3)+\log(1/\epsilon)+1
\bigr).
}
\tag{13}
\]

Equivalently,

\[
\boxed{
R
=O_{a,w}
\left((L+\log\log Y+\log(1/\epsilon))^2\right).
}
\tag{14}
\]

## 7. Calibration at the repaired stripper scale

The adjudicated isolated-stripper theorem uses

\[
L=\frac{1}{2a}\log\log Y+O_a(\log\log\log Y).
\]

At this support, (14) becomes

\[
\boxed{
R=O_{a,w,\epsilon}((\log\log Y)^2).
}
\tag{15}
\]

Thus **every vertically remote off-line zero outside a polylog-logarithmic physical-height window is analytically harmless in aggregate**, even without knowing whether some of those far zeros lie farther from the critical line than the target.

This replaces the raw Epoch-32 numerical taper evidence by a deterministic theorem.

## 8. What remains after this theorem

The full one-window problem is now reduced to a finite near sector

\[
|\gamma-Y|<R,
\qquad
R=O_a((\log\log Y)^2)
\]
at the natural isolated support scale.

The number of zeros in this near sector is finite and, by (10), at most

\[
O(R\log Y)
=O_a(\bigl(\log\log Y\bigr)^2\log Y).
\]

The endpoint finite-jet and Fejer support-scan theorems compress important subregimes of this near sector. A completely efficient synthesis for the whole near sector still requires either a right-edge/exposed-zero reduction or a better joint horizontal/vertical cluster theorem.

The all-height arithmetic tail problem remains separate.

## 9. Prior-art boundary

Compactly supported Gevrey windows and their subexponential Fourier decay are classical. The Riemann--von Mangoldt unit-cell count is classical. The contribution here is the exact way these tools close the far-detuning gap in the adjudicated quartet-defect operator and show that the old numerical far-sector experiment is not load-bearing.