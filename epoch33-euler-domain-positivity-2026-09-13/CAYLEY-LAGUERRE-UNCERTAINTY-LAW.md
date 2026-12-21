# Cayley--Laguerre resolution/arithmetic uncertainty law

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact scaling synthesis across the Weil-stripper and adaptive Euler-center coordinates. **RH remains open.**

## 1. Two exact scales from the adaptive trace

Let a hypothetical right-half off-line zero be

\[
u_\rho=a+i\gamma,
\qquad a>0,
\]
and choose the asymptotically optimal Cayley center

\[
c\sim\gamma.
\]

At trace order `n`, write

\[
\tau=\frac nc.
\]

Two independently proved statements now meet.

### Spectral amplification

`CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md` gives

\[
g_{\max}\sim\frac a c.
\]

Hence the corresponding interior-pole factor grows at the linear level as

\[
\boxed{
\exp(ng_{\max})
=\exp\!\left((1+o(1))\frac{na}{c}\right)
=\exp((1+o(1))a\tau).
}
\tag{1}
\]

### Arithmetic range

`ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md` proves that at the same scaled order `n/c=tau`, every prime power with

\[
\log m>2\tau+\delta
\]
is exponentially suppressed in the center, for every fixed `delta>0`.

Thus the exponential transition occurs at

\[
\boxed{
X_{\rm active}=\exp(2\tau+o(\tau)).
}
\tag{2}
\]

Equivalently,

\[
\boxed{
\log X_{\rm active}
\sim\frac{2n}{c}.
}
\tag{3}
\]

## 2. Eliminate the trace order

Combining (1)--(2),

\[
\boxed{
\exp(ng_{\max})
=X_{\rm active}^{a/2+o(1)}.
}
\tag{4}
\]

Thus a **linear** pole/trace amplitude with horizontal displacement `a` can gain only the `a/2` power of the active arithmetic range.

For a quadratic energy or squared defect,

\[
\boxed{
\exp(2ng_{\max})
=X_{\rm active}^{a+o(1)}.
}
\tag{5}
\]

This is the Cayley--Laguerre uncertainty law:

> **spectral magnification and arithmetic reach are not independent knobs; increasing one forces the other through the exponent `a`.**

## 3. Recovery of the Epoch-32 polylogarithmic exponent

The repaired isolated Weil stripper has legal critical-line background of size

\[
E_{\rm legal}(\gamma)
\ll (1+L)S\log\gamma,
\]
while its quadratic off-line defect is exponential in the horizontal displacement. Its prime range is

\[
X=e^{2L}.
\]

Suppose in the adaptive Euler-center coordinate that we allow a polylogarithmic active range

\[
\boxed{
X_{\rm active}=(\log\gamma)^B.
}
\tag{6}
\]

By (5), the corresponding quadratic defect scale is

\[
X_{\rm active}^{a+o(1)}
=(\log\gamma)^{Ba+o(1)}.
\]

To dominate a logarithmic legal-zero background one necessarily needs

\[
Ba>1.
\]

Hence

\[
\boxed{
B>\frac1a.
}
\tag{7}
\]

The threshold arithmetic range is therefore

\[
\boxed{
X_{\rm active}
=(\log\gamma)^{1/a+o(1)},
}
\tag{8}
\]

which is exactly the exponent obtained independently from the repaired compact-support Weil-stripper theorem.

This agreement is nontrivial: one derivation uses a compact Fourier/explicit-formula window around the zero height; the other uses a Cayley center at the real point `s0~gamma` and a high-order generalized-Laguerre Euler filter.

## 4. The same 1-2a barrier in linear arithmetic bounds

The elementary prime-side triangle estimate at range `X` is naturally of square-root scale relative to the quadratic test normalization:

\[
\text{unstructured arithmetic size}\sim X^{1/2+o(1)}.
\]

The defect scale from (5) is `X^a`. Therefore a pure magnitude comparison asks for

\[
a>\frac12.
\]

But every nontrivial zeta zero has

\[
0<a<\frac12.
\]

This is the same critical exponent that appeared earlier as the factor

\[
e^{(1-2a)L}.
\]

The present derivation shows that this is not peculiar to the original Fourier window. It is the arithmetic/spectral uncertainty law (5) written in the variable `X=e^(2L)`.

## 5. Dynamic form

The law is useful beyond fixed `tau`. For general center/order pairs with `c` large, define

\[
X_{n,c}:=\exp\!\left(\frac{2n}{c}\right).
\]

Then the Laguerre Cauchy estimate shows that prime powers beyond every fixed factor in the logarithmic scale of `X_(n,c)` are exponentially damped, while an optimally centered off-line pole has gain

\[
\boxed{
\text{pole gain}
\asymp X_{n,c}^{a/2}
}
\tag{9}
\]
up to subexponential factors.

Examples:

- `n/c=O(1)`: fixed finite active prime set and fixed pole amplification;
- `n/c~(log log gamma)/(2a)`: polylogarithmic active range and polynomial-in-`log gamma` defect gain;
- `n/c~(log gamma)/a`: polynomial-in-height active range and enough raw amplification to beat a background of size polynomial in `gamma`.

## 6. Research consequence

Equation (8) explains why changing coordinates alone does not remove the prime-side difficulty. The adaptive Euler center dramatically improves height resolution from quadratic to linear, but the high-order Laguerre filter expands the active prime range in exactly the amount required to preserve the same horizontal-displacement exponent.

So the viable escape is not a better coordinate by itself. It must exploit additional structure such as:

1. sign/coercivity rather than magnitude;
2. zero-correlated arithmetic rigidity;
3. a localized quadratic form whose legal background is smaller than logarithmic scale;
4. a recurrence or positivity theorem compressing the active finite-prime sector.

The main value of the law is that these possibilities can now be judged against one coordinate-invariant benchmark rather than rediscovered separately in each representation.