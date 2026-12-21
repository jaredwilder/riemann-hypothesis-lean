# Finite-moment concentration is not support confinement

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact negative-control theorem clarifying the remaining RH gap.

The arithmetic concentration theorem gives, for every fixed finite `p`,

\[
W_p(\nu_T,\delta_{1/2})\ll_p\frac1{\log T}.
\]

This is strong average concentration. It is not logically capable of proving RH by itself.

## Countermodel

Fix any displacement `d in (0,1/2)`. Let `M_T` tend to infinity like `T log T`, and define the symmetric probability measure

\[
\nu_T
=\left(1-\frac2{M_T}\right)\delta_{1/2}
+\frac1{M_T}\delta_{1/2-d}
+\frac1{M_T}\delta_{1/2+d}.
\]

For every finite `p>0`,

\[
\int|x-1/2|^p\,d\nu_T(x)
=\frac{2d^p}{M_T}\to0.
\]

Thus every finite Wasserstein distance to the critical-line atom tends to zero faster than any `1/log T` rate demanded above.

But the support radius is fixed:

\[
\boxed{
\sup_{x\in\operatorname{supp}\nu_T}|x-1/2|=d>0
}
\]

for every `T`.

So

\[
\boxed{
W_p\to0\ \forall p<\infty
\quad\not\Longrightarrow\quad
W_\infty=0.
}
\]

## RH interpretation

Zero density and finite moments control how much mass can be off the line. RH asks whether **any support at all** is off the line.

The tomography program therefore separates the frontier cleanly:

- arithmetic zero density already gives finite-`p` concentration at the natural `1/log T` scale;
- a proof of RH needs a genuinely support-level rigidity principle, not a stronger finite moment estimate of the same type.

This is why the new arithmetic bridge is real progress in quantifying the tomograph while not being mistaken for closure.
