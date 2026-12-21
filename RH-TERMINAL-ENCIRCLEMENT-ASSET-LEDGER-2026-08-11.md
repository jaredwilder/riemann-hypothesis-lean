# RH terminal encirclement — recovered asset ledger (2026-08-11)

**Author:** Jared Wilder  
**Campaign:** Riemann Hypothesis — Ten-Round Terminal Encirclement  
**Court disposition:** `StrictFrontierTheorem`  
**RH closed:** `false`  

> This is a historical estate-recovery publication of the exact claim/status/authority ledger from the 2026-08-11 ten-round campaign. It does **not** claim a proof of the Riemann Hypothesis. Later work in this repository supersedes the research frontier; this file preserves the earlier theorem/kill inventory so it cannot disappear from the estate.

## Terminal wall recorded by the campaign

Compactified-Ratio Collective-Saddle Positivity for consecutive Toeplitz minors

## Claim ledger

| ID | Round | Status | Recorded authority | Exact ledger claim |
|---|---:|---|---|---|
| `R1-A` | 1 | `BANKED_WITH_TOPOLOGY_DEPENDENCY` | proof sketch + standard Weil criterion | Countable dense Gram reduction; RH failure has finite rational negative witness after fixing a continuous Weil test space. |
| `R1-X` | 1 | `KILLED` | audit | Unjustified positive rank-one decomposition of the prime side. |
| `R2-A` | 2 | `BANKED` | exact algebra | Re rho=1/2 iff \|(rho-1)/rho\|=1. |
| `R2-C` | 2 | `BANKED` | proof in packet | Absolutely convergent weighted transformed-zero moments are bounded by M0 for all n iff RH. |
| `R2-D` | 2 | `BANKED` | proof in packet | Toeplitz PSD hierarchy from weighted moments is equivalent to RH. |
| `R3-A` | 3 | `BANKED` | standard complex analysis | xi(s)=F(s(1-s)); F entire of order 1/2, genus zero. |
| `R3-B` | 3 | `BANKED_WITH_STANDARD_THEOREM` | Stieltjes moment theorem + analytic continuation argument | RH iff transformed power-sum sequence is Stieltjes. |
| `R3-D` | 3 | `BANKED` | exact calculus | h(x)=xi'(sigma)/[(2sigma-1)xi(sigma)] with sigma>1. |
| `R4-P` | 4 | `BANKED` | exact Laplace transform | Prime Gaussian heat kernel formula. |
| `R4-X` | 4 | `KILLED` | asymptotic diagnosis | Crude archimedean domination of prime kernel. |
| `R5-X` | 5 | `KILLED` | exact derivative sign | Atomwise complete monotonicity / literal prime SOS. |
| `R5-A` | 5 | `BANKED_SUFFICIENT_LEMMA` | Hurwitz/Rouche/Laguerre-Polya | Real-rooted locally-uniform approximants would imply RH. |
| `R6-G` | 6 | `BANKED` | exact zero dynamics | Adjacent heat-flow gap evolution identity. |
| `R6-X` | 6 | `KILLED` | explicit counterexample | Generic derivative-to-function hyperbolicity propagation. |
| `R7-V` | 7 | `BANKED` | exact calculus | Critical-value logarithmic derivative equals inverse-square zero energy. |
| `R8-A` | 8 | `BANKED` | exact algebraic/dynamical proof | R_j=\|H_t(c_j)\|/g_j^2 is strictly increasing while adjacent zeros are real and distinct. |
| `R8-X` | 8 | `KILLED_AS_RH_CLOSE` | genericity audit | R8-A alone prohibits Newman collision. |
| `R9-A` | 9 | `BANKED` | Desnanot-Jacobi | D_{r+1,k}D_{r-1,k}=D_{r,k}^2-D_{r,k-1}D_{r,k+1}. |
| `R9-X` | 9 | `KILLED` | exact algebra | Condensation alone propagates tail positivity inward. |
| `T10-1` | 10 | `BANKED` | exact series/integral interchange | G(z)=∫Phi(u) cosh(u sqrt(z)) du; each fixed-u atom is PF_infinity. |
| `T10-3` | 10 | `BANKED` | determinant multilinearity | Exact positive-measure determinant lift for D_{r,k}. |
| `T10-4` | 10 | `BANKED_NO_GO` | exact r=2 algebra | Natural symmetrized determinant integrand has both signs. |
| `T10-6` | 10 | `BANKED_STANDARD` | Jacobi-Trudi | D_{r,k} is the rectangular Schur value s_(k^r) under h_n=a_n. |
| `T10-8` | 10 | `BANKED` | exact change of measure | Normalized block entries are gamma ratios times full MGF of X_k=2 log U under the k-tilted Phi measure. |
| `CSP` | 10 | `UNPROVED_CANDIDATE` | none | Uniform compactified-ratio collective-saddle positivity would close all sufficiently high orders; an additional effective all-k closure for the finitely many residual orders is required before RH follows. |

## External receipts recorded in the source ledger

- `arXiv:2607.16795` — D_{r,k}>0 for r>=2 and k>=10^18 r^3; critical complementary region open.
- `arXiv:2602.20313v2` — Certified negative 5x5 Toeplitz minor for continuous de Bruijn-Newman kernel; stronger v1 threshold claims partly withdrawn.
- `arXiv:2602.04022` — Finite prime-derived Weil approximants lie on critical line; convergence strategy remains open.
- `arXiv:1801.05914` — de Bruijn-Newman constant Lambda >= 0.
- `Clay Mathematics Institute` — Riemann Hypothesis remains a Millennium Prize Problem.

## Authority firewall

- `BANKED` records a surviving campaign result under the source's stated authority; it is not automatically Lean/kernel verification.
- `KILLED` / `KILLED_AS_RH_CLOSE` items are preserved because they define failed routes and prevent later resurrection.
- `BANKED_STANDARD` and `BANKED_WITH_STANDARD_THEOREM` explicitly depend on standard external mathematics.
- `UNPROVED_CANDIDATE` is not a theorem.
- The source ledger explicitly records `rh_closed = false`.

## Provenance

Recovered verbatim at the claim/status/authority level from the estate file `RH-ASSET-LEDGER.json`, originally inside `RH-TERMINAL-ENCIRCLEMENT-2026-08-11.zip`. The corresponding terminal report states that the campaign did not prove RH and identifies the surviving reduction to consecutive Toeplitz determinants and collective scale-mixing.