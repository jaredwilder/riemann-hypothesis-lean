# Classical exposed-zero / Turan bridge to the cluster-renormalization program

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** literature bridge and scale calibration, not a novelty claim. **RH remains open.**

## 1. Why this bridge matters

The adjudicated Epoch-32 program independently arrived at a local question:

> given one hypothetical off-line zero, can nearby off-line zeros cancel every tuned defect probe?

There is substantial classical prior art on precisely the generic cancellation aspect of this problem. Turan's power-sum method, later sharpened by Pintz and used explicitly by Schlage-Puchta, first localizes to a right-edge or **exposed zero** and then applies a finite power-sum theorem to the small set of zeros still capable of competing with it.

This note records that bridge so the current program does not rediscover classical machinery under new language.

## 2. Schlage-Puchta's exposed-zero reduction

In *Oscillations of the error term in the prime number theorem* (arXiv:1912.00853), Schlage-Puchta uses the following classical Turan local-density lemma.

If `delta>0`, `sigma>1/2+2delta`, `T` is sufficiently large, and zeta has no zero in

\[
\Re s\ge\sigma,
\qquad
|\Im s-T|<\log T,
\]
then the thin square

\[
\sigma-\delta\le\Re s\le\sigma,
\qquad
|\Im s-T|<\delta/2
\]
contains at most

\[
0.71\,\delta\log T
\]
zeros, multiplicity counted.

A zero satisfying the right-edge hypothesis is called **exposed** in that paper.

The same paper proves that if

\[
\rho_0=\sigma_0+i\gamma_0,
\qquad
\sigma_0>1/2,
\]
is sufficiently high, then there is an exposed zero

\[
\rho_1=\sigma_1+i\gamma_1
\]
with

\[
\boxed{
\sigma_1\ge\sigma_0,
\qquad
\gamma_1\le2\gamma_0.
}
\tag{1}
\]

Thus a hypothetical RH counterexample can be replaced, at controlled height cost, by a right-edge counterexample.

This is classical input and should be credited as such.

Reference:

- J.-C. Schlage-Puchta, *Oscillations of the error term in the prime number theorem*, arXiv:1912.00853.

## 3. The classical finite cancellation battery

Schlage-Puchta then invokes the Kolesnik--Straus form of Turan's second main theorem for power sums. In one standard formulation, for complex numbers `z_1,...,z_n` and every `m>0`, some integer

\[
m<\nu\le m+n
\]
satisfies a quantitative lower bound of the form

\[
\frac1{|z_1|^\nu}
\left|\sum_{j=1}^nz_j^\nu\right|
\ge
\left(\frac{n}{4e(m+n)}\right)^n.
\tag{2}
\]

The exact constant is less important here than the structural point:

\[
\boxed{
\text{n competing exponentials}
\longrightarrow
\text{a finite battery of at most n additional powers}.
}
\]

This is the classical ancestor of the support-scan idea in the present packet.

## 4. Translation into the quartet-defect coordinates

For a target off-line quartet at displacement `a` and height `Y`, a competitor with displacement `b<=a` and detuning `xi` carries the leading endpoint factor

\[
z=\exp\{-2[(a-b)-i\xi]L_0\}.
\tag{3}
\]

At the support multiple `qL_0`, the corresponding leading factor is `z^q`. Thus the leading boundary-layer cancellation problem is literally a finite power-sum problem in the same sense as (2).

The modern packet adds two things that the generic power-sum theorem does not encode:

1. the exact signed Weil/quartet operator whose negative eigenvalue is being protected;
2. much stronger compression in structured regimes, such as the bounded two-dimensional resolution-cell theorem and the positive-weight co-maximal Fejer scan.

But the **generic statement that finitely many competitors cannot cancel every scale is classical Turan territory.**

## 5. Worst-case scale calibration

The price of the generic Turan theorem is severe. If the exposed-zero localization leaves `n` competitive zeros, the lower bound in (2) can be exponentially small in `n`.

The local-density theorem naturally permits

\[
n=O(\delta\log Y)
\]
competitors in a horizontal strip of width `delta`.

Therefore a completely generic no-structure treatment can lose

\[
\exp[-O(\delta\log Y)]
=Y^{-O(\delta)}.
\]

To compensate with a quartet defect whose raw negative scale grows like `exp(2aL)`, one is naturally driven toward

\[
\boxed{L=O(\log Y)}
\tag{4}
\]
in the worst adversarial configuration, rather than the much more efficient

\[
L=O(\log\log Y)
\]
obtained for isolated, fixed-gap, or bounded-resolution-cell clusters.

A compact-support explicit formula at (4) sees primes up to a polynomial scale `Y^C` rather than a polylogarithmic scale.

This is not a defect in Turan's theorem. It quantifies the price of making **no structural assumption on the competitive zero phases.**

## 6. What the new cluster theorems buy

The current packet should therefore be read as a hierarchy of improvements over the generic fallback:

- **isolated target:** `L~log log Y`;
- **fixed horizontal gap:** still `L~log log Y`;
- **bounded horizontal/vertical resolution cell:** a fixed finite confluent battery, still only a `log log log Y` correction to the efficient scale;
- **co-maximal positive packet family:** finite Fejer support scan governed by effective packet count;
- **completely unstructured exposed cluster:** classical Turan/Kolesnik--Straus finite power-sum fallback, potentially costing `L=O(log Y)`.

So the program's distinctive local objective is no longer to prove mere finite detectability. Classical power-sum theory already supplies that kind of mechanism. The objective is to prove enough zeta-specific structure to remain in the **efficient** `log log Y` / polylog-prime regime.

## 7. Relation to PNT oscillations

Classical Turan/Pintz theory turns a hypothetical off-line zero into a lower bound / oscillation of the prime-number-theorem error term. That does not contradict known unconditional arithmetic: such an oscillation is exactly what a hypothetical off-line zero would cause.

This is the crucial global lesson for the noise-stripper program:

> local exposure of an exceptional zero is not yet exclusion of that zero.

After the local zero-side signal has been isolated, one still needs an arithmetic theorem whose prime side **cannot realize** the corresponding signal.

That is the genuinely RH-level step.

## 8. Current boundary

The local machinery now has both modern exact coordinates and a classical generic fallback. The unresolved question is no longer

> can a finite cluster hide forever?

It is

\[
\boxed{
\text{what zeta-specific arithmetic law forbids the exposed negative certificate?}
}
\]

This is the seam on which the next prime-side attack should focus.