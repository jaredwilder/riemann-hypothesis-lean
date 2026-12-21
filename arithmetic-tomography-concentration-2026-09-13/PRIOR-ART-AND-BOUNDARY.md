# Prior-art and magnitude boundary — arithmetic tomography concentration

**Date:** 2026-09-13

## Classical ingredients

None of the following is claimed as new:

- the zero-density function `N(sigma,T)`;
- Selberg's near-critical-line estimate;
- Jutila's refinement;
- Riemann-von Mangoldt;
- the layer-cake identity for moments/tail functions;
- Wasserstein distance to a point mass;
- the Weil explicit formula;
- the classical Laguerre inequality and the fact that its first rung alone is not sufficient for real-rootedness.

In particular, classical literature already phrases Selberg's theorem as saying that almost all zeta zeros lie in a shrinking neighborhood of the critical line.

## What is new in this release record

The contribution claimed here is **estate synthesis and exact translation**, not invention of zero density:

1. identify the Epoch-31 moving-edge Littlewood tomograph exactly with the integrated zero-density tail;
2. convert the published Selberg/Jutila bound into the full family `M_p(T) << T (log T)^(1-p)` for the horizontal divisor;
3. express the result as `W_p(nu_T,delta_1/2) << 1/log T` for every finite `p>=1`;
4. push the same arithmetic tail bound through the newly extracted fixed-radius Jensen tomograph to obtain an `L^1` detector-leakage theorem;
5. isolate the exact finite-p versus support (`W_infinity`) gap explaining why this substantial concentration still does not prove RH;
6. close two tempting estate couplings with explicit no-gos: the Gaussian Branch-M explicit formula is horizontally sign-indefinite, and first-rung Laguerre positivity is not real-rootedness.

A public timestamp records this synthesis. It should not be cited as a historical-priority claim for the component theorems.

## Literature anchors

- A. Selberg, 1946: near-critical-line zero-density estimate of shape `N(sigma,T) << T log T T^{-c(sigma-1/2)}` with `c=1/4`.
- M. Jutila, *Zero-density estimates for L-functions*, Acta Arithmetica 32 (1977), 55–62.
- A. Simonič, *Explicit zero density estimate for the Riemann zeta-function near the critical line*, J. Math. Anal. Appl. 491 (2020), 124303.
- Classical Laguerre / Laguerre–Pólya literature; the first Laguerre inequality is necessary, not sufficient by itself, for real-rootedness in the ambient real-entire class.

## Magnitude

This packet supplies the first genuinely **external inequality on the post-export tomograph** recovered in this mining pass. It upgrades the representation program from

`we can reconstruct the horizontal measure`

to

`classical arithmetic already forces that reconstructed probability measure into an O(1/log T) horizontal scale in every finite Wasserstein metric, and forces the Jensen detector's outer mass to decay exponentially in the rescaled tube width.`

The remaining RH gap is support-level: eliminate every exceptional atom, not merely almost all mass.
