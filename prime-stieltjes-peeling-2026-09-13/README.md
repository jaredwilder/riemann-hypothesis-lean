# Prime-side Stieltjes peeling — an exception-sensitive route with linear height phase scale

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact synthesis built from the estate's quotient/Stieltjes coordinate; prime-side arithmetic representation is classical. **Not an RH proof.**

The preceding mining rounds isolated two complementary regimes:

- zero density strongly constrains the **mass** of the horizontal tomograph but cannot rule out a finite exceptional set;
- the reciprocal/Li coordinate reacts to one exceptional zero, but its natural amplification scale is quadratic in height, `n ~ gamma^2/d`.

The quotient coordinate already present in the estate gives a potentially sharper exception-sensitive mechanism.

## 1. Quotient the functional equation

Write

\[
t=s(1-s),
\qquad
\xi(s)=F(t).
\]

The quotient function `F` has order `1/2` and genus zero. Its zero divisor is

\[
\tau_\rho=\rho(1-\rho).
\]

Define, for `x>0`,

\[
\boxed{
h(x)=-\frac{F'(-x)}{F(-x)}
=\sum_k\frac1{x+\tau_k}.}
\]

The sum is the resolvent/Stieltjes transform of the transformed zero divisor.

For

\[
\sigma(x)=\frac{1+\sqrt{1+4x}}2>1,
\]

one has exactly

\[
\boxed{
h(x)=\frac1{2\sigma(x)-1}\frac{\xi'(\sigma(x))}{\xi(\sigma(x))}.}
\]

Thus every `h(x)` with `x>0` lives in the half-plane where the zeta Euler/prime series is absolutely convergent. In particular,

\[
\boxed{x=2\Longleftrightarrow\sigma=2,}
\]

a convenient fixed arithmetic base point.

## 2. Derivative moments are exception-sensitive

For every `n>=0`, termwise differentiation gives

\[
\boxed{
q_n(x):=\frac{(-1)^n}{n!}h^{(n)}(x)
=\sum_k(x+\tau_k)^{-(n+1)}.}
\]

Under RH every `tau_k` is positive real, so

\[
\boxed{q_n(x)>0\qquad(x>0,n>=0).}
\]

Therefore one rigorously negative `q_n(x)` is an arithmetic-side refutation certificate.

## 3. One off-line pair has linear-in-height phase scale

For a hypothetical

\[
\rho=\frac12-d+i\gamma,
\qquad0<d<1/2,
\]

its quotient zero is

\[
\boxed{
\tau
=\gamma^2+\frac14-d^2+2id\gamma.}
\]

At arithmetic base point `x>0`, write

\[
x+\tau=re^{i\theta_x}.
\]

Then

\[
\boxed{
\theta_x=\arctan
\frac{2d\gamma}{x+\gamma^2+1/4-d^2}.}
\]

A conjugate pair contributes

\[
\boxed{
2r^{-(n+1)}\cos((n+1)\theta_x)
}
\]

to `q_n(x)`.

For fixed `x,d` and large `gamma`,

\[
\theta_x\sim\frac{2d}{\gamma},
\]

so the first phase reversal is naturally at

\[
\boxed{
n_{phase}\sim\frac{\pi\gamma}{4d}.}
\]

That is **linear in zero height**, a major sensitivity improvement over the reciprocal/Li `gamma^2/d` amplification law.

## 4. Peeling is load-bearing

The improvement does not come for free. The derivative moments strongly emphasize the nearest poles. A high exceptional pole is invisible behind lower transformed zeros unless those lower poles are subtracted or otherwise controlled.

If all transformed zeros with smaller `|x+tau|` have been rigorously identified, define the residual resolvent by subtracting their exact pole terms. If the next residual shell is a unique nonreal conjugate pair and there is a modulus gap to the rest, the pair exponentially dominates high derivative moments and forces negative subsequences.

This gives a concrete **verified-low-zero peeling -> prime-side exception detector** architecture.

## 5. Derivative-free finite differences

Numerical differentiation is unnecessary. For step `eta>0`,

\[
\boxed{
\frac{(-1)^n}{n!\eta^n}\Delta_\eta^nh(x)
=
\sum_k
\frac1{\prod_{j=0}^n(x+\tau_k+j\eta)}.}
\]

Under RH every summand is positive. A negative certified finite difference therefore also refutes RH.

Every sample `h(x+j eta)` remains at `sigma>1` and is prime-computable. This turns the quotient criterion into a derivative-free arithmetic test family.

## 6. What this accomplishes

This is the first route extracted in the post-export mining that simultaneously has:

- direct arithmetic access in the absolutely convergent prime half-plane;
- single-exception sensitivity rather than density sensitivity;
- a quantified phase-resolution law that is linear, not quadratic, in zero height;
- an exact finite-difference implementation that does not require numerical derivatives.

It still does **not** prove RH. The remaining engineering/theorem burdens are substantial: rigorous lower-pole peeling, tail control, conditioning of high-order finite differences, and handling non-generic equal-modulus residual shells.

Those burdens are now precise enough to attack rather than being hidden inside a generic “Stieltjes criterion.”

See `PRIME-STIELTJES-PEELING-THEOREM.md`, `FINITE-DIFFERENCE-ARITHMETIC-FALSIFIER.md`, and the verifier receipt.
