# Arithmetic constraints on the zero tomograph

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact transfer theorems from classical zero-density input into the post-export Littlewood/Jensen tomography coordinates. **Not an RH proof.**

This packet asks the next question after the one-radius and moving-edge tomography results:

> once the zero divisor is information-complete in the detector coordinates, does known arithmetic information impose a genuine quantitative restriction on that reconstructed measure?

Yes. Classical near-critical-line zero-density theorems immediately become concentration theorems for the horizontal tomograph and leakage bounds for the Jensen field.

The key point is that this is **not another equivalent coordinate**. The zero-density estimate is external arithmetic/analytic input. It bounds the tomographic measure without assuming RH.

## Main outputs

1. `ARITHMETIC-CONCENTRATION-THEOREM.md` — exact layer-cake identities, transfer of Selberg/Jutila zero density to every horizontal moment, and Wasserstein concentration of the normalized horizontal divisor at scale `1/log T`.
2. `JENSEN-LEAKAGE-BOUND.md` — the same zero-density theorem bounds the fraction of fixed-radius Jensen-field mass leaking outside a widened critical-line tube.
3. `EXPLICIT-FORMULA-GAUSSIAN-NOGO.md` — explains why the Epoch-31 Gaussian Weil explicit-formula crosscheck, although exact, is not coercive in horizontal displacement: an off-line quartet contributes an oscillatory cosine factor of changing sign.
4. `HEAT-FIRST-RUNG-NOGO.md` — the first Laguerre heat witness is not by itself a support theorem; a classical polynomial counterexample has nonreal zeros while the first Laguerre expression is strictly positive on the real axis.
5. `FINITE-P-VS-SUPPORT-NOGO.md` — shows exactly why the arithmetic concentration still does not close RH: every finite `L^p`/Wasserstein moment may collapse while one exceptional off-line atom survives. RH is an `L^infinity` / support statement.
6. `verify_arithmetic_tomography.py` + `VERIFIER-OUTPUT.txt` — deterministic checks of the finite-divisor layer-cake identities, moment identity, Gaussian quartet formula, Laguerre counterexample, and the finite-p/support negative control.

## Classical external input

Write

\[
N(\sigma,T)=\#\{\rho=\beta+i\gamma:\beta>\sigma,\ 0<\gamma\le T\}
\]

with multiplicity. Selberg proved a bound of the form

\[
N(\sigma,T)\ll T\log T\,T^{-c(\sigma-1/2)}
\]

with `c=1/4`. Jutila later improved this near-line form to every fixed `c<1` (with a constant depending on `c`). This packet treats that theorem as external published input; it does not re-prove zero density.

References used for the boundary:

- A. Selberg, 1946 near-critical-line zero-density theorem;
- M. Jutila, *Zero-density estimates for L-functions*, Acta Arith. 32 (1977), 55–62;
- A. Simonič, *Explicit zero density estimate for the Riemann zeta-function near the critical line*, J. Math. Anal. Appl. 491 (2020), 124303, for an explicit modern Selberg-form treatment.

## Magnitude

The positive result is strong but sharply bounded:

\[
\boxed{
W_p(\nu_T,\delta_{1/2})\ll_{p,c}\frac1{\log T}
\qquad (1\le p<\infty),
}
\]

where `nu_T` is the multiplicity-normalized horizontal zero measure up to height `T`.

Equivalently, if horizontal displacement is rescaled by `log T`, its tails are uniformly exponential under the Selberg/Jutila input.

For the fixed-radius Jensen tomograph, the fraction of total detector mass lying outside the tube

\[
|\Re c-1/2|<r+\delta
\]

is `O_c(T^{-c delta})`.

So known arithmetic already says that the tomograph is overwhelmingly concentrated at horizontal scale `1/log T`.

But no finite-moment statement rules out a single exceptional atom. That is the exact remaining difference between **density/concentration** and **RH support confinement**.
