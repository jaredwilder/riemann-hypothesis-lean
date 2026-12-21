# Why the Epoch-31 Gaussian explicit-formula bridge is not coercive in horizontal displacement

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact algebraic no-go for the Gaussian test family used in Branch M. The Weil explicit formula itself is classical.

Epoch 31 verified the Gaussian Weil explicit formula numerically to residuals near the working floor. That successfully crossed the old strip/domain mismatch. It did **not** produce an upper bound on horizontal zero displacement.

The reason can be stated exactly.

## 1. Off-line zero coordinate

Write an off-line zero as

\[
\rho=\frac12+d+i\gamma.
\]

In the explicit-formula spectral coordinate used by Branch M,

\[
z_\rho=\frac{\rho-1/2}{i}=\gamma-id.
\]

Take the even Gaussian test

\[
h_s(z)=e^{-z^2/(2s^2)}.
\]

The functional-equation/conjugation quartet produces the spectral points

\[
\pm\gamma\pm id.
\]

Because the Gaussian is even, the total quartet contribution is

\[
\boxed{
4\exp\left(-\frac{\gamma^2-d^2}{2s^2}\right)
\cos\left(\frac{\gamma d}{s^2}\right).
}
\tag{1}
\]

## 2. Sign indefiniteness

The cosine factor changes sign as `gamma d/s^2` varies. Therefore a larger horizontal displacement does not force a larger positive Gaussian zero-side contribution. Distinct off-line quartets can reinforce or cancel.

So the implication

\[
\text{small/controlled Gaussian explicit-formula sum}
\Longrightarrow
\text{small horizontal displacement measure}
\]

is false without additional structure.

The Branch-M equality was a valid and useful crosscheck, but **the test family used there is not a positive coercive functional of the tomographic displacement**.

## 3. What would be needed

A direct explicit-formula proof of RH through this route would need a family of admissible test functions whose zero-side quadratic/sign structure forces support on the real spectral axis. That is precisely the type of quantified positivity appearing in Weil-style RH criteria; it is not supplied by checking one Gaussian or any finite list of Gaussian widths.

This no-go explains why the branch reached an exact arithmetic identity yet did not move the support theorem.
