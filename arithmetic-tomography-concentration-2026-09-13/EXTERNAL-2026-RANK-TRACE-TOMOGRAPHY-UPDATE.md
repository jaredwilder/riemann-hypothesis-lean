# External 2026 update: rank–trace critical-line mass in tomography coordinates

**Author of this translation:** Jared Wilder  
**Date:** 2026-09-13  
**Underlying theorem:** Levent Alpöge and Ralph Furman, *More than two thirds of the zeta zeros are simple and on the critical line* (arXiv:2608.13637, August 2026).  
**Attribution:** the zero-proportion theorem is external work. This note only translates it into the estate's tomography coordinates.

## 1. External theorem

Alpöge–Furman prove unconditionally that, asymptotically, at least two thirds of the nontrivial zeta zeros counted with multiplicity are simple and lie on the critical line. With the Montgomery–Taylor window the constant is approximately

\[
\kappa_{\rm MT}=0.67250\ldots .
\]

They also obtain a distinct-zero proportion approximately

\[
\delta_{\rm MT}=0.83625\ldots .
\]

The proof replaces the RH-dependent positivity in Montgomery's pair-correlation argument by a rank–trace / inertia inequality for a finite compression of Weil's Hermitian form. The theorem is accompanied by Lean formalization.

## 2. Horizontal tomograph translation

Let

\[
\nu_T=\frac1{Z(T)}\sum_{0<\gamma\le T}m_\rho\delta_{\beta_\rho}
\]

be the normalized horizontal zero divisor from the arithmetic-concentration packet.

Every simple critical-line zero contributes one unit of source mass at `1/2`. Therefore the external theorem implies

\[
\boxed{
\liminf_{T\to\infty}\nu_T(\{1/2\})
\ge 0.67250\ldots .
}
\tag{1}
\]

This is qualitatively different from zero density. Zero density says almost all mass lies **near** the line; (1) says a fixed macroscopic fraction lies **exactly on** the line.

Combining the two inputs gives the current unconditional source picture:

- at least `67.25% + o(1)` of multiplicity-weighted source mass is already an atom at `1/2`;
- for every fixed `c<1`, the total mass farther than `delta` from the line is `O_c(T^{-c delta})`;
- every finite Wasserstein distance to the line atom is `O(1/log T)`.

## 3. Jensen-field translation

For a fixed Jensen radius `r`, each zero contributes the same total kernel mass `pi r^2/2`. Hence the source sub-divisor consisting of simple on-line zeros contributes at least

\[
0.67250\ldots-o(1)
\]

of the **total integrated Jensen source mass**.

This is a statement about the linear source decomposition. Overlap of positive kernels means it should not be misread as a pointwise fraction of the observed field.

The zero-density leakage theorem remains complementary: the fraction of total Jensen mass outside the widened tube `|Re c-1/2|<r+delta` is `O_c(T^{-c delta})`.

## 4. Multiplicity-blindness is statistically reduced, not closed

Let `N_d(T)` denote the number of distinct zeros and `N(T)` the multiplicity count. The external bound

\[
N_d/N\ge0.83625\ldots-o(1)
\]

implies

\[
\boxed{
\frac{N(T)-N_d(T)}{N(T)}
\le0.16375\ldots+o(1).
}
\tag{2}
\]

So the old Epoch-31 observation that the horizontal displacement aggregate is blind to multiplicity remains logically correct, but current external mathematics now bounds the **global amount of multiplicity excess** to at most about `16.375%` asymptotically.

It does not prove every zero simple, which is what the PTS route ultimately requires.

## 5. Remaining gap

The combined current picture is strong in measure and still weak in support:

\[
\text{large exact atom on line}
+\text{exponentially small far tail}
+\text{finite-}p\text{ concentration}
\]

does not exclude a single exceptional off-line pair.

The support-level rigidity problem therefore survives intact, but the hypothetical counterexample set is now much more tightly characterized in the estate's own coordinates.
