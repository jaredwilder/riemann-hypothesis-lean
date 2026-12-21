# Fixed-gap local clusters remain polylogarithmically exposable

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** third-adjudication corollary combining the repaired isolated-stripper theorem with the softmax masking bound. Local theorem only; not RH.

## Setup

Assume a target quartet centered near height `Y` has horizontal displacement `a>0`. In the localized off-line cluster that materially interacts with the tuned window, assume:

1. every partner has horizontal displacement
   \[
   b_j\le a-\eta
   \]
   for some fixed `eta>0`;
2. the local partner count obeys
   \[
   m(Y)=O(\log Y),
   \]
   consistent with the standard unit-height zero-count scale;
3. the legal critical-line background obeys the standard unconditional unit-interval count `O(log Y)`;
4. far off-line sectors are absent or have been bounded separately.

The fourth condition is essential: this is a **local cluster theorem**, not a global RH argument.

## Cluster term

The exact Rayleigh theorem gives

\[
\Theta_L\le(4+o(1))m(Y)e^{-2\eta L}.
\]

Take any fixed `epsilon>0` and choose

\[
\boxed{
L=\frac{1+\epsilon}{2\eta}\log\log Y+O(1).
}
\]

Then

\[
\Theta_L
=O((\log Y)^{-\epsilon})\to0.
\]

So the target's negative spectral strength asymptotically retains its isolated value.

## Legal-line background

The Pass-2 repaired Gallagher estimate gives

\[
E_{\rm legal}(Y)
\ll_a (1+L)S_a(L)\log Y,
\]

while the target negative quadratic contribution is of order `S_a(L)^2`.

Because `eta<=a`, the same choice of `L` satisfies

\[
S_a(L)
\asymp e^{2aL}
\gg L\log Y.
\]

Thus for sufficiently large `Y` the target cluster's negative contribution dominates the legal line background.

## Corollary

> **Fixed-gap local exposure.** Under assumptions 1–4, every fixed `epsilon>0` admits a tuned compact-support Weil test with
> \[
> L=\frac{1+\epsilon}{2\eta}\log\log Y+O(1)
> \]
> that exposes the target quartet for sufficiently large `Y`.

The associated compact-support prime range is

\[
\boxed{
\exp(2L)
=(\log Y)^{(1+\epsilon)/\eta+o(1)}.
}
\]

So a positive horizontal gap does **not** destroy the polylogarithmic-prime-range architecture. It changes the exponent from one governed by the target displacement `a` to one governed by the smaller horizontal separation scale `eta`.

## Interpretation

The genuinely difficult local configurations are not arbitrary clusters. They are clusters containing many off-line quartets with displacement within

\[
O(1/L)
\]

of the maximal displacement.

Equivalently, the local problem has sharpened to **near-co-maximal horizontal crowding**.

This does not solve the separate all-height tail/compression problem.
