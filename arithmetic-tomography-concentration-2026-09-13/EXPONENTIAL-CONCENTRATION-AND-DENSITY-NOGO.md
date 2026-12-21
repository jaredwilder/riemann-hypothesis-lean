# Exponential tomographic concentration — and why no finite-slope density theorem can prove RH

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact corollary / no-go from the arithmetic-concentration theorem.

## 1. Exponential integrability of the rescaled displacement

From the Selberg/Jutila transfer,

\[
\nu_T\{|x-1/2|>\delta\}\ll_c T^{-c\delta}.
\]

Set

\[
Y_T=(\log T)|x-1/2|.
\]

Then

\[
\Pr(Y_T>u)\ll_c e^{-cu}.
\]

For every fixed `a` with `0<a<c`, integration of the tail gives

\[
\begin{aligned}
\mathbb E e^{aY_T}
&=1+a\int_0^\infty e^{au}\Pr(Y_T>u)\,du\\
&\ll_{a,c}1.
\end{aligned}
\]

Equivalently,

\[
\boxed{
\int T^{a|x-1/2|}\,d\nu_T(x)
\ll_{a,c}1
\qquad(0<a<c).
}
\tag{1}
\]

So the known arithmetic input controls more than every polynomial moment: it gives a uniform exponential Orlicz-type bound on the naturally rescaled horizontal tomograph.

## 2. Why even this does not see finite exceptional zeros

Suppose, as a negative control, that all but one reflection pair of the `Z(T) asymp T log T` zeros lie on the line, while one pair remains at fixed displacement `d in (0,1/2)`.

Its normalized mass is `asymp 1/(T log T)`. Its contribution to (1) is of order

\[
\frac{T^{ad}}{T\log T}
=\frac{T^{ad-1}}{\log T}.
\]

For every `a<1` and every `d<1/2`, this tends to zero rapidly. Thus the entire Selberg/Jutila exponential-concentration family is compatible with a persistent finite counterexample set.

## 3. Finite-slope density no-go

More generally, suppose one has a zero-density theorem of the linear-exponent form

\[
N(1/2+\delta,T)
\ll T^{1-c\delta+o(1)}
\tag{2}
\]

with some fixed finite slope `c>0`.

For a fixed displacement `delta`, (2) forces eventual zero-freeness only if

\[
1-c\delta<0,
\qquad\text{i.e.}\qquad
c\delta>1.
\]

To prove RH one would need this for **every** `delta>0`. No finite constant `c` can satisfy `c delta>1` for arbitrarily small positive `delta`.

Therefore

\[
\boxed{
\text{no zero-density theorem with a fixed finite linear exponent slope can by itself imply RH.}
}
\tag{3}
\]

This includes the classical Density Hypothesis

\[
N(\sigma,T)\ll_\varepsilon T^{2(1-\sigma)+\varepsilon}
=T^{1-2\delta+\varepsilon},
\]

which is vastly stronger than current near-line zero density but still permits a growing number of zeros at every fixed displacement `delta<1/2`.

## 4. Research consequence

Improving `c=1/4` to `c<1`, or even all the way to the density-hypothesis slope `c=2`, improves concentration constants and tail rates. It does not cross the logical type boundary from **mass control** to **support exclusion**.

The next RH-relevant theorem must therefore contain one of the following genuinely different ingredients:

- a rigidity mechanism turning small mass into zero mass;
- a support theorem / unique-continuation principle for the zero divisor;
- an arithmetic inequality whose violation is forced by even one off-line pair, independent of its density;
- an all-scale positivity/inertia statement that counts exceptional pairs individually.

That is a sharper target than “improve zero density.”
