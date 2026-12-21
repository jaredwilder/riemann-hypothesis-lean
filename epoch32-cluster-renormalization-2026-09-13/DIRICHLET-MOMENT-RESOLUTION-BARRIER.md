# Dirichlet-polynomial moment resolution barrier — repaired scaling

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** corrected scaling audit for the standard high-moment / mean-value strategy applied to the tuned prime polynomial. **RH remains open.**

## Correction notice

The first version of this note dropped the `log k` contribution coming from Gaussian-strength moment growth `(C k Sigma^2)^k` at the natural support `L ~ c log log T`. That contribution is **not** lower order there. The terminal conclusion — ordinary high moments remain a density tool and do not exclude every exceptional height — survives, but the finite-support exponent must be corrected.

## 1. Self-consistent scales

At support `L`, the compact explicit formula uses prime powers up to

\[
X=e^{2L}.
\]

After dividing out the common probe norm scale, an off-line target of horizontal displacement `a` asks us to control a normalized prime-polynomial value of size

\[
V\asymp e^{2aL}.
\]

Write

\[
D(t)=\sum_{n\le X}a_n n^{-it},
\qquad
\Sigma^2=\sum_{n\le X}|a_n|^2,
\]

with `log Sigma=o(L)` for the normalized von-Mangoldt/window scale considered here.

## 2. Moment-resolution ceiling

The `2k`-th moment is the mean square of `D(t)^k`, whose length is `X^k`. Ordinary time orthogonality therefore remains in its clean regime only while

\[
X^k\lesssim T,
\qquad
k\lesssim k_{\max}:=\frac{\log T}{2L}.
\]

Grant the strategy the optimistic Gaussian-strength bound

\[
\int_T^{2T}|D(t)|^{2k}dt
\le T(Ck\Sigma^2)^k
\]

for every `k<=k_max`. Markov gives

\[
\operatorname{meas}\{|D|\ge V\}
\le
T\left(\frac{Ck\Sigma^2}{V^2}\right)^k.
\tag{1}
\]

Using the largest resolvable order,

\[
k=(1-o(1))\frac{\log T}{2L},
\]

we obtain the corrected logarithmic exponent

\[
\boxed{
\frac{\log\operatorname{meas}\{|D|\ge V\}}{\log T}
\le
1-2a
+
\frac{\log k}{2L}
+
\frac{\log(C\Sigma^2)}{2L}
+o(1).
}
\tag{2}
\]

The `log k` term cannot in general be discarded.

## 3. Natural stripper scale

Let

\[
L=C_0\log\log T
\]

with fixed `C_0>0`. Then

\[
\log k=\log\log T+o(\log\log T),
\]

and, assuming `log Sigma=o(L)`, (2) becomes

\[
\boxed{
\operatorname{meas}\{|D|\ge V\}
\lesssim
T^{\,1-2a+1/(2C_0)+o(1)}.
}
\tag{3}
\]

At the minimal repaired isolated-stripper scale

\[
C_0=\frac1{2a},
\]

the ideal Gaussian moment method gives only

\[
\boxed{
\operatorname{meas}\{|D|\ge V\}
\lesssim T^{\,1-a+o(1)}.
}
\tag{4}
\]

So the earlier `T^(1-2a)` claim at the **minimal** `log log T` support was too strong.

## 4. Enlarged subpolynomial prime range

The `1-2a` exponent is recovered as an infimum over larger support scales. If

\[
\log\log T=o(L),
\qquad
L=o(\log T),
\]

then `log k=o(L)`, while the prime range `X=e^(2L)=T^{o(1)}` remains subpolynomial. Equation (2) then gives

\[
\boxed{
\operatorname{meas}\{|D|\ge V\}
\lesssim T^{\,1-2a+o(1)}.
}
\tag{5}
\]

Thus `1-2a` is the best exponent obtained by this idealized ordinary-moment mechanism after allowing support to grow above the minimal stripper scale; it is **not** the exponent at the minimal scale itself.

## 5. What survives

For every RH-relevant

\[
0<a<1/2,
\]

both (3) and its optimized limit (5) retain a positive power of `T`. Hence even ideal Gaussian ordinary moments remain compatible with isolated exceptional heights.

The correct conclusion is therefore:

> **ordinary high-moment / time-orthogonality technology remains a density mechanism, not a support-exclusion mechanism.**

This statement survives the repair.

What does **not** survive is the stronger statement that the natural minimal support directly gives the exponent `1-2a`.

## 6. Frequency-resolution interpretation

The obstruction has two pieces:

1. frequency resolution limits the usable order to `k <= log T/(2L)`;
2. Gaussian combinatorics costs a factor of order `k^k`.

At minimal `L ~ log log T`, the second cost is of the same exponential order as one `a`-unit in the density exponent. Increasing `L` suppresses this combinatorial penalty relative to the target exponent, but never turns a positive-power exceptional-set estimate into an empty-set theorem for `a<1/2`.

## 7. Research consequence

Do not build further claims on the discarded minimal-scale exponent. The live escape remains the same but is now stated more accurately:

\[
\boxed{\text{use information that is special to a zeta-zero height, not generic large-value frequency.}}
\]

Candidates include pointwise zero-conditioned identities, multiplicative rigidity, or a prime-side functional whose sign/coercivity is not paid for through generic moment resolution.

## 8. External context

Guth--Maynard's 2026 large-value theorems substantially improve actual Dirichlet-polynomial large-value bounds and consequent zero-density estimates. The present calculation is only a structural idealization of the ordinary power/mean-value route; it does not supersede their results.

Reference:

- L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, Annals of Mathematics 203 (2026), 623--675.
