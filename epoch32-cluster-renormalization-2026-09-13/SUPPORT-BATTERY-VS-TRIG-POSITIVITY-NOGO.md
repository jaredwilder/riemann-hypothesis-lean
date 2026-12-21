# Support-scale batteries do not inherit classical trigonometric prime positivity

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** variable-mismatch no-go / prior-art boundary. **RH remains open.**

## 1. Tempting idea

The cluster-renormalization packet produces finite batteries of support scales. Classical zero-free-region arguments for zeta use nonnegative trigonometric polynomials to exploit `Lambda(n)>=0` on the prime side.

It is tempting to identify these two finite batteries and hope that the local cluster compression automatically creates a prime-side sign.

That identification is false.

## 2. Classical trigonometric positivity varies the HEIGHT harmonic

Let

\[
P(\theta)=\sum_{k=0}^Kb_k\cos(k\theta)\ge0
\]
with `b_k>=0`. Classical de la Vallee Poussin / Stechkin / Kadiri-style arguments combine logarithmic derivatives at

\[
\sigma,
\quad \sigma+it,
\quad \sigma+2it,
\quad\ldots,
\quad \sigma+Kit.
\]

On the Euler-product side this produces

\[
\sum_n\frac{\Lambda(n)}{n^\sigma}
P(t\log n),
\]
which is nonnegative term by term because both `Lambda(n)` and `P` are nonnegative.

This is genuine multiplicative positivity and is classical. Modern optimized zero-free regions continue to use favorable nonnegative trigonometric polynomials.

## 3. The Epoch-32 battery varies SUPPORT, not height

For the tuned Weil stripper at a fixed candidate height `Y`, the prime term at support `L` is

\[
P_L(Y)
=2\sum_{n\le e^{2L}}
\frac{\Lambda(n)}{\sqrt n}
G_L(\log n)\cos(Y\log n).
\tag{1}
\]

The endpoint/Fejer/confluent cluster batteries use several supports

\[
L_1,L_2,\ldots,L_K
\]
while keeping the same candidate height `Y`.

A positive linear combination gives

\[
\sum_{j=1}^Kb_jP_{L_j}(Y)
=
2\sum_n\frac{\Lambda(n)}{\sqrt n}
\left(\sum_jb_jG_{L_j}(\log n)\right)
\cos(Y\log n).
\tag{2}
\]

The oscillatory factor is still

\[
\boxed{\cos(Y\log n),}
\]
not `cos(jY log n)`.

Therefore the support index `j` cannot be inserted into a nonnegative trigonometric polynomial in the prime phase.

## 4. Exact variable mismatch

Classical positivity uses

\[
\boxed{Y\longmapsto kY}
\]
and hence creates harmonics `cos(kY log n)`.

Cluster compression uses

\[
\boxed{L\longmapsto L_k}
\]
and changes the amplitude/window `G_L(log n)` while leaving `cos(Y log n)` untouched.

These are different group actions. No choice of nonnegative coefficients in the support variable converts (2) into

\[
\sum_n a_n P(Y\log n),
\qquad P\ge0,
\]
unless additional height-shifted explicit formulas are introduced.

But height-shifted formulas at `kY` no longer all carry the same target zero at height `Y`; the defect term that motivated the cluster battery is then present only in the `k=1` component.

## 5. Consequence

The finite local geometry battery does **not** automatically inherit the classical prime-side sign mechanism.

This kills the shortcut

\[
\text{finite endpoint battery}
+\Lambda\ge0
\Longrightarrow
\text{prime-side positivity}.
\]

The remaining options are genuinely harder:

1. prove pointwise cancellation for the fixed-height tuned prime polynomial;
2. design a new mixed height/support functional in which a nonnegative harmonic polynomial still retains a coercive target defect;
3. find a different multiplicative positivity mechanism altogether.

## 6. Prior-art boundary

Nonnegative trigonometric-polynomial zero-free-region methods are classical and highly optimized. See, for example, the modern explicit work of Mossinghoff, Trudgian and Yang, where a polynomial

\[
P_K(x)=\sum_{k=0}^Kb_k\cos(kx),
\qquad b_k\ge0,
\quad P_K(x)\ge0,
\]
is a central component of the zero-free-region argument.

The present note makes no novelty claim about that method. It records the precise reason it does not directly solve the fixed-height support-scale problem produced by the Epoch-32 cluster compression.