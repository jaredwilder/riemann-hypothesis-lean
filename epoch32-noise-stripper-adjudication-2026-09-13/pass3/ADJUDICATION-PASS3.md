# Epoch 32 adjudication — Pass 3 / synthesis sweep

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Mode:** third independent sweep, now combining only claims that survived the first two adjudications. **RH remains open.**

## Executive result

The first adjudication killed the proposed constant cluster floor. The second restored the isolated `log log Y` stripper scale. The third pass shows these statements fit together much more tightly than the raw run recognized:

> **Cluster masking is controlled by a soft maximum of the partners' horizontal displacements.**

For a target quartet with displacement `a`, support `L`, and partner displacements `b_j<=a`, an exact Rayleigh estimate gives a masking budget

\[
\Theta_L
=
\sum_j\left(\frac{P_{a,b_j}(L)}{S_a(L)}\right)^2,
\]

where

\[
S_a(L)=\frac{\sinh(2aL)}{2a}-L
\]

and

\[
P_{a,b}(L)
=
\frac{\cosh((a+b)L)-1}{a+b}
+
\frac{\cosh((a-b)L)-1}{a-b}
\]

with the second term interpreted as `0` at `b=a`.

If `Theta_L<1`, then the raw quartet cluster operator obeys

\[
\boxed{
\frac{|\lambda_{\min}(Q_L)|}{2S_a(L)}
\ge1-\Theta_L.
}
\]

This bound is independent of the partners' vertical detunings and discards their negative contributions, so it is conservative.

For every fixed gap `eta>0`, if all partners satisfy

\[
b_j\le a-\eta,
\]

then uniformly over those partners

\[
\Theta_L
\le (4+o(1))m e^{-2\eta L}.
\]

Therefore a fixed finite cluster with a unique maximal horizontal displacement is asymptotically **unmasked**:

\[
\boxed{
\frac{|\lambda_{\min}(Q_L)|}{|\lambda_{\rm iso}(a,L)|}
\ge1-o(1).
}
\]

The generic no-uniform-floor theorem from Pass 1 is fully compatible with this. To beat a fixed displacement gap at large support, the adversary needs exponentially increasing local complexity.

## Local polylogarithmic exposure corollary

Combine the Pass-2 legal-background estimate

\[
E_{\rm legal}(Y)
\ll_a (1+L)S_a(L)\log Y
\]

with the softmax bound. Suppose, in a local window around height `Y`:

- a target quartet has displacement `a>0`;
- every other off-line partner has displacement at most `a-eta`, with fixed `eta>0`;
- the local number of partners is `m(Y)=O(log Y)`;
- far off-line sectors are absent or separately controlled.

Then for every fixed `epsilon>0`, choosing

\[
\boxed{
L=\frac{1+\epsilon}{2\eta}\log\log Y+O(1)
}
\]

forces `Theta_L -> 0` and makes the target defect dominate the legal line energy. The compact-support prime range remains

\[
\boxed{
e^{2L}=(\log Y)^{(1+\epsilon)/\eta+o(1)}.}
\]

Thus **fixed-gap finite/local clusters do not destroy the polylogarithmic exposure architecture.** The hard local regime is near-co-maximal horizontal crowding, `a-b_j = O(1/L)` or smaller.

## KBK bridge back to Epoch 31 tomography

The same masking budget is asymptotically an exponentially tilted horizontal moment:

\[
\Theta_L
\le
(4+o(1))e^{-2aL}
\sum_j e^{2Lb_j}.
\]

For the reflection-symmetric local horizontal divisor

\[
\mu=\sum_j(\delta_{b_j}+\delta_{-b_j}),
\]

\[
\sum_j e^{2Lb_j}
\le
\int\cosh(2Lx)\,d\mu(x).
\]

But Epoch 31's Littlewood potential reconstructs `mu` and evaluates every even convex horizontal statistic. In particular, if

\[
H(t)=\int(x-t)_+\,d\mu(x),
\]

then symmetry gives the exact identity

\[
\boxed{
\int (\cosh(2Lx)-1)\,d\mu(x)
=8L^2\int_0^\infty H(t)\cosh(2Lt)\,dt.
}
\]

So the local cluster-conditioning quantity is **not a separate geometry from the tomography work**. It is an exponential convex functional of the same horizontal source measure.

This identifies a concrete arithmetic target:

\[
\boxed{
\text{control a local exponentially tilted horizontal zero moment.}
}
\]

Classical global zero-density estimates control global exponential moments when the tilt is below the density exponent, but that is not enough for a single local height window. The missing theorem is therefore more specific than generic zero density: a local exponential-moment/rigidity estimate, or an arithmetic mechanism that prevents near-co-maximal horizontal crowding.

## Corrected frontier after three adjudications

1. **Isolated defect:** asymptotically exposed at `L ~ (log log Y)/(2a)`.
2. **Fixed-gap local cluster:** exposed at `L ~ (log log Y)/(2eta)` and still polylogarithmic prime range.
3. **Arbitrary complexity at fixed support:** no positive uniform floor; Pass 1 no-go remains.
4. **Near-co-maximal cluster:** the genuine local conditioning frontier.
5. **All heights:** still requires a separate global zeta-specific tail/compression theorem.

The terminal obstruction has therefore moved upward from

> "prove a constant floor for every cluster"

—which is false—to

> **quantify or arithmetically exclude near-co-maximal horizontal crowding, then obtain a global tail theorem.**

## Files

- `SOFTMAX-MASKING-BOUND.md`
- `TOMOGRAPHY-TO-MASKING-BRIDGE.md`
- `LOCAL-POLYLOG-EXPOSURE.md`
- `verify_pass3_softmax.py`
- `VERIFIER-OUTPUT.txt`
