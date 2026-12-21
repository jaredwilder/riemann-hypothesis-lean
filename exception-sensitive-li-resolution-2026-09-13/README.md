# Exception-sensitive resolution of the reciprocal-spectrum / Li coordinate

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact sensitivity analysis of the estate's reciprocal-spectrum criterion and its relation to the classical Keiper–Li coordinate. **Not an RH proof.**

The arithmetic-tomography pass isolated the missing logical type: a theorem that reacts to even one off-line pair, regardless of density.

The estate already contained such an all-order coordinate:

\[
z_\rho=1-\frac1\rho.
\]

The critical line is exactly `|z_rho|=1`; an off-line functional-equation pair contains one transformed point with modulus `R>1`. The same power `z_rho^n` is the basic exceptional-zero amplifier in Li/Keiper theory.

This packet quantifies the resolution cost.

For a hypothetical left-of-line zero

\[
\rho=\frac12-d+i\gamma,
\qquad0<d<\frac12,
\]

set

\[
A=\gamma^2+(1/2-d)^2,
\qquad
B=\gamma^2+(1/2+d)^2=A+2d.
\]

Then

\[
\boxed{R^2=\frac BA=1+\frac{2d}{A}.}
\]

The elementary logarithm bounds give

\[
\boxed{
\frac dB\le\log R\le\frac dA.
}
\]

Thus the e-fold order

\[
n_e=\frac1{\log R}
\]

satisfies

\[
\boxed{
\frac Ad\le n_e\le\frac Bd,
}
\]

so at high zero height

\[
\boxed{n_e\sim\frac{\gamma^2}{d}.}
\]

The estate's absolutely convergent reciprocal moments use the weight

\[
w_\rho=\frac1{|\rho(1-\rho)|^2}=\frac1{AB}.
\]

The order at which this one zero's amplified weighted magnitude `w_rho R^n` reaches one is exactly

\[
\boxed{
n_{\rm unit}=\frac{\log(AB)}{\log R},}
\]

hence

\[
\boxed{
\frac{A\log(AB)}d
\le n_{\rm unit}\le
\frac{B\log(AB)}d
}
\]

and therefore

\[
\boxed{
n_{\rm unit}\sim\frac{4\gamma^2\log\gamma}{d}.}
\]

This is not a guarantee that the global moment criterion fails exactly at `n_unit`; phase cancellation and other zeros matter. It is the intrinsic amplification scale of one exceptional source atom in that coordinate.

The Li quartet contribution is likewise oscillatory with exponentially growing envelope `R^n+R^{-n}`. Classical work already establishes the asymptotic non-tempered behavior of Li coefficients if RH is false. The contribution here is to connect that fact quantitatively to the estate's tomography/sensitivity question and expose the `gamma^2/d` resolution law.

## Magnitude of the Epoch-31 order-60 Li run

The raw 100-round packet computed Li coefficients through order 60 at two working precisions. Those finite values remain a useful software/crosscheck receipt, but this theorem calibrates their support reach.

Even for a hypothetical off-line zero as low as `gamma≈14.13` with a very large displacement `d=0.25`, the e-fold order is about `800`; with `d=0.1` it is about `2000`. The weighted reciprocal-moment unit-amplitude scales are larger still, about `8.5e3` and `2.1e4` respectively.

Therefore order 60 should not be described as meaningful high-height exceptional-zero exclusion. Its value in the campaign was verification of the Li-computation branch, not support progress.

## Research consequence

This coordinate has the correct **logical type** for the new frontier: one exceptional off-line zero eventually matters even if it has zero density.

Its weakness is quantitative rather than logical:

\[
\boxed{
\text{exception sensitivity} \quad\text{but}\quad
\text{resolution cost }\asymp\gamma^2/d
}
\]

before weight suppression is included.

That gives the next design criterion for a stronger arithmetic rigidity mechanism: preserve single-exception sensitivity while improving the height/displacement amplification law.

See `RECIPROCAL-LI-RESOLUTION-THEOREM.md` and the deterministic verifier for exact formulas and calibration tables.
