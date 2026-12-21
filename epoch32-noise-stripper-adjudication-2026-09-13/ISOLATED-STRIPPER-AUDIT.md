# Isolated sinh-window stripper — exact core, missing adapter, and repair path

**Author:** Jared Wilder  
**Status:** adjudication of Epoch-32 K21/K25/K51/K52.

## 1. Exact core that survives

For the quartet defect kernel

\[
K_a(u,v)=2(\cosh(a(u-v))-1)
\]

on `[-L,L]`,

\[
\phi_a(u)=\sinh(au)
\]

is an exact eigenfunction. Since odd/even cross integrals vanish,

\[
\int_{-L}^L K_a(u,v)\sinh(av)\,dv
=
-2\left(\int_{-L}^L\sinh^2(av)\,dv\right)\sinh(au),
\]

and

\[
\int_{-L}^L\sinh^2(av)\,dv
=
\frac{\sinh(2aL)}{2a}-L.
\]

Hence

\[
\boxed{\lambda_a(L)=-\left(\frac{\sinh(2aL)}a-2L\right)}.
\]

This theorem is kernel-checked in the source packet.

## 2. The legal-line energy can be bounded without a fake finite frequency window

Let

\[
F(x)=\widehat\psi(x),
\qquad
\psi(u)=\sinh(au)\mathbf1_{[-L,L]}(u),
\]

and let `gamma` run over critical-line ordinates. Define

\[
M(t)=\#\{\gamma:|\gamma-t|\le1/2\}
\]

with multiplicity.

For a differentiable `F`, averaging the fundamental theorem of calculus over the centered unit interval gives

\[
|F(x)|^2
\le
\int_{x-1/2}^{x+1/2}
\left(|F(t)|^2+|F(t)F'(t)|\right)dt.
\]

Summing this inequality at `x=gamma-Y` and interchanging sum/integral yields the exact weighted bound

\[
\boxed{
\sum_\gamma|F(\gamma-Y)|^2
\le
\int_{\mathbb R}M(Y+t)
\left(|F(t)|^2+|F(t)F'(t)|\right)dt.
}
\tag{1}
\]

This is the correct legal-background adapter.

## 3. Why source K25 is not yet unconditional as filed

The source replaced `M(Y+t)` in (1) by a constant `M(Y)` on an informal "effective window" and then used

\[
2\pi(1+L)S M(Y),
\qquad
S=\frac{\sinh(2aL)}{2a}-L.
\]

But `F` is the Fourier transform of a compactly supported function, so it has infinite frequency support. There is no literal finite effective window. The source's own authority object marked the `N(T)`-to-`M(Y)` transfer adapter as `PENDING`.

Therefore:

- the algebraic closing implication formalized in Lean is correct;
- the external analytic hypothesis `legal <= 2 pi (1+L) S M` was not proved for the actual zeta ordinate sum;
- K25/K26 should be published as a **conditional skeleton**, not an unconditional zeta theorem.

## 4. Exact autocorrelation removes one numerical weakness

For `|t|<=2L`, the autocorrelation of the sinh window is exactly

\[
\boxed{
G_{a,L}(t)
=
\frac{\sinh(2aL-a|t|)}{2a}
-\left(L-\frac{|t|}{2}\right)\cosh(a|t|),
}
\tag{2}
\]

and is zero outside this interval.

This replaces the source's interpolation-based autocorrelation and makes the prime-side compact-support term exact up to arithmetic summation.

## 5. K52 is not prime-only

The source's `r1146_one_window_L9.py` hard-codes

```text
M = 3
```

and the follow-up `r1147_k52_rigor.py` obtains that local occupancy by calling `mpmath.zetazero`.

Therefore the advertised "FIRST PRIME-ONLY WINDOW EXCLUSION" is misnamed. It is better classified as:

> **a prime-evaluated one-window positive control, conditional on a zero-derived local occupancy input and non-rigorous archimedean quadrature.**

That is still useful engineering evidence, but it is not an independent arithmetic certificate.

## 6. Concrete repair path

Use equation (1) with a fully explicit envelope for `M(t)` obtained from a published zero-count bound. For example Hasanalizade–Shen–Wong prove

\[
\left|
N(T)-\frac{T}{2\pi}\log\frac{T}{2\pi e}
\right|
\le
0.1038\log T+0.2573\log\log T+9.3675
\]

in their 2022 work (see arXiv:2107.06506 for the statement).

Then:

1. bound `M(Y+t)` explicitly from `N(Y+t+1/2)-N(Y+t-1/2)`;
2. evaluate the weighted integral in (1) with interval arithmetic;
3. use the exact autocorrelation (2);
4. evaluate the finite prime-power sum with integer/interval arithmetic;
5. enclose the gamma and pole terms rigorously;
6. compare the resulting total legal/defect upper bound to the exact isolated defect.

Preliminary non-rigorous engineering during adjudication indicates that the conservative zero-count envelope may require somewhat larger support than the source's `L=9`. This is a repair problem, not evidence that the architecture is impossible.

## 7. Magnitude

The exact `sinh` eigenpair is a clean explicit theorem. The broad negative-spectrum strategy is classical Weil/Bombieri territory, so the claim should be positioned as an explicit solvable local model / specialized coordinate, not a new RH criterion.

The prime-side certification architecture remains worth pursuing only after the weighted legal-energy adapter is made fully rigorous.
