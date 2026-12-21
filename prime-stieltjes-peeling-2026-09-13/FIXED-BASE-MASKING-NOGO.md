# Fixed-base derivative signs can be masked forever — peeling is mathematically necessary

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact generic no-go theorem for the unpeeled resolvent derivative test.

The prime-side resolvent packet gives the RH-necessary conditions

\[
q_n(x)=\frac{(-1)^n}{n!}h^{(n)}(x)>0.
\]

It would be tempting to hope that checking **all** derivative signs at one convenient base point such as `x=2` is already equivalent to RH.

That is false in the generic resolvent class.

## Theorem — one closer real pole can mask a farther nonreal pair at every order

Fix `x>0`. Let a positive-real pole have shifted distance

\[
s=x+a>0.
\]

Let a nonreal conjugate pair have shifted location

\[
x+\tau=re^{i\theta},
\qquad
x+\bar\tau=re^{-i\theta},
\]

with

\[
0<s<r.
\]

Give the real pole positive integer multiplicity `M`. The derivative moments are

\[
q_n
=\frac{M}{s^{n+1}}
+2r^{-(n+1)}\cos((n+1)\theta).
\]

Using `cos>=-1`,

\[
q_n
\ge
\frac{M}{s^{n+1}}-\frac2{r^{n+1}}.
\]

Therefore `q_n>=0` for every `n>=0` whenever

\[
M\ge2\left(\frac sr\right)^{n+1}
\]

for every `n`. Since `s/r<1`, the right side is maximal at `n=0`. Hence the single condition

\[
\boxed{M\ge\frac{2s}{r}}
\tag{1}
\]

implies

\[
\boxed{q_n\ge0\quad\text{for every }n>=0}
\]

even though the spectral divisor contains a nonreal pair.

### Simple-pole corollary

If

\[
\boxed{r\ge2s,}
\]

then `M=1` already satisfies (1). Thus **one simple nearer positive-real pole can mask one farther nonreal conjugate pair at every derivative order**.

## Consequence for the zeta route

The quotient zeros have size roughly `tau~gamma^2`. Low critical-line zeros are therefore dramatically closer to the fixed arithmetic point `x=2` than a hypothetical high exceptional pair.

This theorem shows that raw fixed-base complete-monotonicity signs can remain positive forever in a generic configuration despite a far nonreal pair. High derivative order does not automatically solve the masking problem; it emphasizes the nearest poles even more strongly.

Therefore the load-bearing step in `PRIME-STIELTJES-PEELING-THEOREM.md` is not optional:

\[
\boxed{
\text{rigorously subtract / control the nearer verified poles before testing the residual shell.}
}
\]

This no-go prevents the prime-side route from being misrepresented as a one-point complete-monotonicity proof of RH.
