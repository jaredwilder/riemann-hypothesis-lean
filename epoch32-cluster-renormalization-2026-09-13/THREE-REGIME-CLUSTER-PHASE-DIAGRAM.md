# Three-regime phase diagram for quartet-cluster masking

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** synthesis of exact Epoch-32 adjudication theorems. **RH remains open.**

The adjudication originally left the phrase "near-co-maximal horizontal crowding" as the local obstruction. The dilation and coalescence theorems sharpen that phrase substantially.

Write the dimensionless parameters

\[
A=aL,\qquad
\Delta B_j=(a-b_j)L,\qquad
X_j=\xi_jL.
\]

Because the cluster operator obeys an exact dilation law, these are the natural variables.

## Regime I — coalescent core

If every packet satisfies

\[
|a-b_j|+|\xi_j|=o(1/L),
\]

then all packets converge in dimensionless parameter space to the same quartet. The cluster operator converges in norm to `m` copies of that packet, and

\[
\boxed{
\lambda_{\min}(Q_L)
\sim m\lambda_{\rm iso}(a,L).
}
\]

Thus true coalescence is **not masking**. The principal negative defect becomes stronger.

At the same time, the ordinary packet Gram matrix becomes singular. Hence a collapsing Riesz/frame lower bound is not a valid proxy for the signed exposure strength.

## Regime II — horizontally separated partners

If every competing partner has a fixed positive horizontal gap

\[
b_j\le a-\eta,
\qquad \eta>0,
\]

then the Pass-3 softmax theorem gives

\[
\Theta_L\le(4+o(1))m e^{-2\eta L}.
\]

For local complexity `m(Y)=O(log Y)`, choosing

\[
L\asymp\frac{\log\log Y}{2\eta}
\]

removes the masking while keeping the prime range polylogarithmic in `Y`.

Thus partners at a fixed horizontal gap are also asymptotically **safe**.

## Regime III — resolution-scale annulus

The unresolved local geometry is the intermediate scaling

\[
\boxed{
\Delta B_j=\Theta(1),
\qquad
X_j=\Theta(1).
}
\]

Equivalently,

\[
a-b_j=\Theta(1/L),
\qquad
\xi_j=\Theta(1/L).
\]

Here neither of the two easy mechanisms applies:

- the packets are not close enough to behave as one multiplicity-weighted packet;
- the horizontal gap is not large enough for exponential softmax suppression.

This is the genuine cluster-conditioning zone.

## Why divided differences enter exactly here

When frequency separations shrink like `1/L`, ordinary exponential coordinates become poorly conditioned but do not yet collapse to a single physical packet. Generalized divided differences are the classical coordinates for this confluent regime.

However the Epoch-32 quartet operator is signed. A divided-difference transform on one exponential synthesis side forces an inverse-adjoint transform on the reflected side. Therefore the correct object is a **confluent signed/J-Gram**, not the ordinary Riesz lower bound of the divided-difference dictionary.

This gives the next precise local target:

\[
\boxed{
\text{derive quantitative extreme-eigenvalue bounds for the confluent signed quartet operator in Regime III.}
}
\]

## Relation to the global RH obstruction

Even a complete solution of Regime III would still be window-local. A separate zeta-specific tail/compression theorem is required to rule out a first exceptional window at arbitrarily high height.

The local and global obligations are therefore now cleanly separated:

- **local:** solve the dimensionless resolution-scale signed cluster problem;
- **global:** prove a multiplicative/arithmetic propagation theorem that prevents any exceptional window at all heights.
