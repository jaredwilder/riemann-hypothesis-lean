# Epoch 33 — Euler-domain positivity, adaptive Cayley traces, and prime-span separation

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** active research packet. **RH remains open.**

## Executive result

Epoch 33 moves the exception-sensitive RH program into a real Euler-product coordinate and adapts that coordinate to the height of a hypothetical off-line zero.

The strongest current chain is:

1. a real Euler-point Hausdorff/operator-monotonicity formulation of the classical Pick/Nevanlinna criterion;
2. exact optimal Cayley recentering, improving fixed-center spectral resolution from quadratic to linear in zero height;
3. an adaptive Chebyshev trace whose prime coefficients are generalized Laguerre filters;
4. a sharp arithmetic turning law `log m = 2n/c` and exponentially small prime tail beyond the turning point;
5. an exact finite-prime nullspace stripper annihilating every active prime power below a chosen cutoff;
6. a semiclassical theorem showing that, for every fixed active prime sector, the optimally centered forbidden pole mode becomes asymptotically orthogonal to the active-prime Laguerre span;
7. an exact Christoffel--Darboux reduction of the finite-block growing prime Gram matrix;
8. an exact singular-inner Hardy representation of the entire prime-filter family, yielding a **rigorous growing-polylogarithmic-sector separation theorem with no Laguerre asymptotic assumptions**;
9. an exact geometric-mode decomposition of the archimedean trace and an augmented finite null channel annihilating both active primes and the deterministic archimedean vector.

The arithmetic-noise question has therefore changed type. In the full Hardy geometry, the self-consistent polylogarithmic prime sector is rigorously asymptotically orthogonal to the evaluation functional at an optimally centered forbidden point. In finite blocks, active primes and the archimedean row can be annihilated exactly and the remaining prime tail is exponentially small.

The next frontier is to combine these arithmetic separators with a **cone-preserving / zero-side cancellation argument** strong enough to prevent the target off-line pole from being hidden by legal unit-circle modes or competing off-line poles.

## Core files

- `EULER-POINT-HAUSDORFF-CRITERION.md`
- `CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md`
- `EULER-CENTER-CHEBYSHEV-LAGUERRE-TRACE.md`
- `ADAPTIVE-EULER-CHEBYSHEV-TRACE.md`
- `ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md`
- `CAYLEY-LAGUERRE-UNCERTAINTY-LAW.md`
- `FINITE-PRIME-NULLSPACE-STRIPPER.md`
- `SEMICLASSICAL-PRIME-POLE-ANGLE.md`
- `CHRISTOFFEL-DARBOUX-PRIME-GRAM-REDUCTION.md`
- `PRIME-SINGULAR-INNER-HARDY-GEOMETRY.md`
- `ARCHIMEDEAN-GEOMETRIC-MODES.md`
- `AUGMENTED-ARITHMETIC-NULL-CHANNEL.md`

Numerical receipts:

- `verify_semiclassical_prime_pole_angle.py`
- `SEMICLASSICAL-ANGLE-VERIFIER-OUTPUT.txt`
- `verify_growing_prime_pole_angle.py`
- `GROWING-ANGLE-VERIFIER-OUTPUT.txt`

## Exact Hardy prime geometry

Normalize the Laguerre prime generating function by its Euler damping:

\[
S_{m,c}(z)
=m^{-c}\sum_{n\ge0}(-1)^nL_n^{(-1)}(2c\log m)z^n.
\]

Then exactly

\[
\boxed{
S_{m,c}(z)
=\exp\!\left[-c\log m\frac{1-z}{1+z}\right].
}
\]

So each prime-power filter is a singular inner function and

\[
\boxed{
\langle S_{m,c},S_{n,c}\rangle_{H^2}
=e^{-c|\log m-\log n|}.
}
\]

For the Cayley point of a hypothetical zero `u_rho=a+i gamma`,

\[
\boxed{S_{m,c}(r_\rho)=m^{-u_\rho}.}
\]

At the optimal center `c=|u_rho|`, the normalized reproducing-kernel correlation is

\[
|\langle S_{m,c},\widehat k_{r_\rho}\rangle|^2
=\frac{2a}{c+a}m^{-2a}.
\]

Consequently, for any fixed `B>0` and

\[
X(c)=(\log c)^B,
\]

\[
\boxed{
\operatorname{dist}_{H^2}
\left(
\widehat k_{r_\rho},
\operatorname{span}\{S_{m,c}:m\le X(c),\Lambda(m)>0\}
\right)
\to1.
}
\]

This closes the **growing polylogarithmic prime-sector angle problem in the full Hardy geometry exactly**.

## Finite-block arithmetic null channel

For a finite order block, the active prime rows form a Laguerre matrix. Once the block has more coordinates than active prime powers, a nontrivial nullspace annihilates every active prime contribution exactly.

The deterministic archimedean coefficient vector can be appended as one extra row. `ARCHIMEDEAN-GEOMETRIC-MODES.md` shows that its dominant adaptive mode has phase zero, while the optimally centered forbidden pole has exact quarter-turn phase. Thus adding the arch row does not asymptotically swallow the forbidden direction.

For a null vector of the augmented matrix:

- active prime powers: **exactly zero**;
- full deterministic archimedean block: **exactly zero**;
- remaining prime tail beyond the Laguerre turning cutoff: **exponentially small**.

## Fixed-block semiclassical pole separation

For fixed finite active prime sector and orders

\[
n_c\sim\tau c,\qquad J_c\sim\sigma c,
\]

the forbidden pole mode is

\[
q_c^j,
\qquad
q_c=i\exp\!\left(\operatorname{artanh}(a/c)\right),
\]

an exact quarter-turn wave with a slow envelope.

Each Laguerre prime row is a semiclassical chirp with at most one nondegenerate phase match. Classical uniform Laguerre asymptotics give

\[
\boxed{
\operatorname{dist}
(\widehat p_c,\operatorname{rowspan}V_c)
\to1.
}
\]

The numerical fixed-sector projection falls from about `0.799` at `c=100` to `0.160` at `c=2400`, with the late values tracking `c^-1/2` closely.

## Christoffel--Darboux finite-block reduction

After the invertible weighting `e_k=d_k/sqrt(k)`, the prime-row Gram kernel is exactly

\[
\sum_{k=1}^{N}kL_k^{(-1)}(x)L_k^{(-1)}(y),
\]

hence Christoffel--Darboux gives

\[
N(N+1)
\frac{
L_N^{(-1)}(x)L_{N+1}^{(-1)}(y)
-
L_{N+1}^{(-1)}(x)L_N^{(-1)}(y)
}{x-y}.
\]

For prime-power nodes `x_m=2c log m`, distinct `m,m'<=X` satisfy

\[
|x_m-x_{m'}|\gtrsim c/X.
\]

Thus the finite-block growing-sector conditioning problem is reduced to endpoint Laguerre/Airy data rather than a huge SVD.

## Prior-art boundary

Pick/Nevanlinna, Cayley/Hardy, singular inner functions, Laguerre polynomials, Christoffel--Darboux, Plancherel--Rotach, Airy asymptotics, and stationary phase are classical. Closely related RH programs are active in 2026. No broad priority claim is made.

The estate-specific synthesis currently is

\[
\text{adaptive Euler trace}
\to
\text{Laguerre prime filters}
\to
\text{singular-inner multiplicative semigroup}
\to
\text{exact prime/forbidden-point Hardy separation}
\to
\text{augmented arithmetic null channel}.
\]

Historical priority for this exact synthesis remains unverified.

## Next proof obligation

Do **not** return to generic prime cancellation. The active arithmetic sector is now structurally understood.

The next attack is the zero side:

1. construct a separator that preserves an RH-positive cone (Hardy/Toeplitz/Pick/Weil quadratic form rather than an arbitrary linear functional);
2. import the Epoch-32 cluster/Turán compression so competing off-line poles cannot collectively hide the target;
3. keep the prime/arch annihilation or exponential-tail control compatible with that positive separator.

That is the current smartest seam.
