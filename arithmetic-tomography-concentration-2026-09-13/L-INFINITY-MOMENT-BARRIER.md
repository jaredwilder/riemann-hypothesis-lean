# The `L^∞` barrier: optimizing the full moment hierarchy still cannot turn finite-slope zero density into RH

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact asymptotic consequence / no-go obtained by combining the tomography moment hierarchy with a linear-exponent zero-density bound. **Not an RH theorem.**

## 1. Setup

Let

\[
D_T=\sum_{0<\gamma\le T}m_\rho\delta_{\beta_\rho}
\]

and let

\[
Z(T)=D_T(\mathbb R)\asymp T\log T.
\]

Write

\[
\nu_T=D_T/Z(T)
\]

and define the maximal horizontal displacement

\[
\Delta_T=\max_{0<\gamma\le T}|\beta_\rho-1/2|.
\]

Every support atom of `nu_T` has mass at least `1/Z(T)`.

Assume a zero-density estimate with fixed finite slope `c>0`:

\[
N(1/2+\delta,T)
\le A_c T\log T\,e^{-c\delta\log T}.
\tag{ZD_c}
\]

The arithmetic concentration theorem gives, for every `p>0`,

\[
M_p(T)
\le 2A_c\Gamma(p+1)c^{-p}T(\log T)^{1-p}.
\]

After normalization,

\[
\boxed{
\int |x-1/2|^p\,d\nu_T(x)
\le C_c\,\Gamma(p+1)c^{-p}(\log T)^{-p}
}
\tag{1}
\]

for a fixed constant `C_c` and all sufficiently large `T`.

## 2. Convert an `L^p` bound into support control

Let `x_*` be a support point attaining `Delta_T`. Since its mass is at least `1/Z(T)`,

\[
\int |x-1/2|^p\,d\nu_T(x)
\ge \frac{\Delta_T^p}{Z(T)}.
\]

Combining with (1),

\[
\boxed{
\Delta_T
\le
Z(T)^{1/p} C_c^{1/p}
\frac{\Gamma(p+1)^{1/p}}{c\log T}.
}
\tag{2}
\]

This uses the **entire moment hierarchy**, not one fixed moment.

## 3. Optimize the growing moment order

Take

\[
p=\alpha\log T
\]

with fixed `alpha>0`. Since

\[
\log Z(T)=\log T+O(\log\log T),
\]

we have

\[
Z(T)^{1/p}\to e^{1/\alpha}.
\]

Stirling gives

\[
\Gamma(p+1)^{1/p}\sim \frac{p}{e}
=\frac{\alpha\log T}{e}.
\]

Therefore (2) yields

\[
\boxed{
\limsup_{T\to\infty}\Delta_T
\le
\frac{\alpha e^{1/\alpha}}{ec}.
}
\tag{3}
\]

The function

\[
f(\alpha)=\alpha e^{1/\alpha}
\]

has its unique minimum at `alpha=1`, where `f(1)=e`. Hence the best bound obtainable from the full hierarchy is

\[
\boxed{
\limsup_{T\to\infty}\Delta_T\le\frac1c.
}
\tag{4}
\]

The optimal moment order is asymptotically

\[
\boxed{p\sim\log T.}
\]

## 4. What this says about known and conjectured zero density

For the Selberg/Jutila near-line theorem one has every fixed `c<1`. Then `1/c>1`, so (4) is weaker than the elementary critical-strip bound

\[
\Delta_T<1/2.
\]

More strikingly, the classical Density Hypothesis predicts the slope `c=2`:

\[
N(1/2+\delta,T)\ll_\varepsilon T^{1-2\delta+\varepsilon}.
\]

Putting `c=2` in (4) gives only

\[
\boxed{
\limsup\Delta_T\le1/2,
}
\]

which is exactly the trivial critical-strip width.

Thus:

> **Even if the full Density Hypothesis were granted, feeding it through every moment of the information-complete Littlewood tomograph and optimizing the moment order cannot improve the support bound beyond the critical strip.**

## 5. Structural meaning

This closes a tempting escape hatch in `FINITE-P-VS-SUPPORT-NOGO.md`. The problem is not merely that we fixed `p` too early.

The complete finite-`p` hierarchy, even with `p` growing optimally like `log T`, still cannot convert a finite-slope density estimate into support confinement.

To force `Delta_T=0` by this route, the arithmetic input must change type—for example to a superlinear exponent in horizontal displacement, a rigidity theorem converting tiny mass into zero mass, or an all-scale inequality triggered by a single exceptional pair.

This is why the next serious frontier is **exception-sensitive rigidity**, not stronger finite-slope density.
