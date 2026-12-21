# The Wilder RH mathematical gold atlas — unified theorem map and proof frontier

**Research author:** Jared Wilder  
**Research date / compilation:** 2026-10-27  
**Repository:** `jaredwilder/riemann-hypothesis`  
**Source freeze:** private `main` at `9b1b00c18aa7fb65ca7ae12369aac1b7459b1a5c` (RH-L11, 210 indexed claims/workstreams)  
**Distribution:** **PRIVATE RESEARCH VAULT.** This document preserves, connects, and grades the mathematical findings; it is not a release authorization, a new Lean receipt, or a proof of the Riemann Hypothesis.

## 0. Executive mathematical finding

The research has a coherent structure extending well beyond its finite-height zero-free staircase. Four interfaces repeatedly describe the *same hypothetical obstruction* (a noncritical zero) in very different ways:

1. **Analytic-continuum certificates:** explicit Euler–Maclaurin zeta approximations, projection inequalities, rational error margins, finite rectangles, and formal gluing.
2. **Arithmetic Hardy/Cayley filters:** off-line zeros become evaluation/pole modes; prime powers become exact generalized-Laguerre filters, singular-inner Hardy functions, or time shifts.
3. **Spectral moment/determinant coordinates:** transformed zeros become Hausdorff moments, finite-difference witnesses, rectangular Schur polynomials, and small-rank quartet defects.
4. **Heat-flow zero dynamics:** a hypothetical positive de Bruijn–Newman threshold creates finite multiple-zero collisions; their Hermite unfolding predicts the conditioning of the other detectors.

The deepest common result is not a global RH conclusion; it is **quantified visibility**: the vault identifies exactly when finite mathematical observations can reveal, reconstruct, mask, or fail to detect a spectral exception. Several of the cross-representation formulas are theorem-sized, even when their ingredients are classical and historical priority remains open.

This thematic atlas **supplements**, rather than supersedes, [RH-L10](RH-L10-MATHEMATICAL-ATLAS-2026-10-27.md), [RH-L11](RH-L11-ONE-POINT-PER-BOX-2026-10-27.md), and the [canonical 210-entry novelty ledger](RH-NOVELTY-LEDGER-2026-10-27.md). It adds no fabricated ledger number and does not upgrade an archive label into a fresh Lean compilation.

### The evidence code

| Code | Meaning |
|---|---|
| **K-R** | Original Lean source and successful historical checker receipt for the *specific stated theorem*; not necessarily cold-replayed today. |
| **I** | Independent exact-rational or interval acceptance test with source and outputs; not automatically a Lean-kernel theorem. |
| **D** | Exact algebraic or analytic derivation conditional on explicitly stated hypotheses; requires normal external mathematical scrutiny. |
| **C** | Conditional theorem about a hypothetical off-line zero or `Lambda > 0`; the hypothesis is not asserted. |
| **N** | Negative-control theorem or counterexample disproving an overbroad proof mechanism. |
| **E** | Numerical/candidate evidence, not promoted to a theorem without its analytic transfer and verification gates. |

## 1. The constructive analytic front: from 16,456 evaluations to 136

### 1.1. An analytic witness for every continuum point (I)

The finite Euler–Maclaurin approximation to `(s-1) zeta(s)` is

\[
F_M(s)=(s-1)\sum_{k=1}^M k^{-s}
+n^{-s}\left(n+\frac{s-1}{2}+\frac{s(s-1)}{12n}\right),\quad n=M+1.
\]

For a box, the positive projection `P(s)=alpha Re F_M(s)+beta Im F_M(s)` is proved strictly larger than a rational `ell`, while the fourth-order remainder is separately proved smaller than that margin. This is a **continuum** argument: finitely many sample points are linked to every unsampled interior point by an analytic derivative or Taylor bound.

The height-14 source lattice comprises **136 rectangles / 36 height bands** covering `[1/2,1] x [0,14]` with no geometric gaps. The repository's independently checked rational witnesses passed the **136 projection** and **136 remainder** obligations. Its successive projection sampling costs were:

| Certificate layout | Exact rational evaluation points | Relative to the original |
|---|---:|---:|
| Uniform 11 x 11 grid | 16,456 | 1x |
| Adaptive vertex grids | 508 | 32.39x fewer |
| Cell-centered grids | 231 | 71.24x fewer |
| **Second-order Taylor: one center/box** | **136** | **121x fewer** |

The RH-L11 one-center lower bound is

\[
P(s)\ge P(c)-\frac w2 G_\sigma-\frac h2 G_t
-\frac{H}{8}(w^2+h^2),
\]

with `H` a **whole-box rational upper bound** for `|F_M''|`, and all 136 lower-margin decisions checked with exact fractions. The recorded uniform slack is **greater than `2/5`**. These are substantial certified-inequality engineering results, not isolated floating-point samples.

**Formal boundary:** the 200-source box/band bank includes 109 generated boxes, 36 generated bands and archived CLEAN-labelled variants, but the complete unconditional height-14 band assembly is **not yet cold-compiled as one Lean theorem**. The conditional glue must have each box/band premise discharged. The exact point/remainder tests establish their own arithmetic inequalities, not automatically the entire Lean dependency graph. The first positive zeta zero is beyond height 14, so this is a bounded-height certificate, not all-height RH. The pole at `s=1` is excluded from any assertion that zeta is holomorphic there.

**Primary records:** [one-center theorem](RH-L11-ONE-POINT-PER-BOX-2026-10-27.md), [136-box bank](proof-packets/2026-10-27-l09/cert4-bank/), [L09 audit](RH-L09-DEEP-MATH-AUDIT-2026-10-27.md).

### 1.2. Different global and formal theorems are genuinely independent (K-R)

The bank separately records source and checker receipts for the formalization of **Hardy's 1914 critical-line infinitude theorem**, a **critical-line-inclusive zero-free rectangle to height `2.77`**, the **explicit de la Vallée Poussin right-edge region** of `1/(30,000,000 log |t|)` scale, and **Dirichlet-character DVP and distinct-zero counting** transfers. Hardy says *infinitely many* line zeros, not *every* zero. DVP controls a neighborhood of `Re(s)=1`, not the full central strip. Their formal implementation and interfaces are the research assets; the classical assertions are not novel rediscoveries.

**Records:** [L09 theorem-by-theorem audit](RH-L09-DEEP-MATH-AUDIT-2026-10-27.md), [Lean packets](proof-packets/2026-10-27-l09/).

## 2. The arithmetic Hardy front: prime powers as exact operators

### 2.1. Optimal Cayley centering changes height resolution (D)

For a hypothetical off-line zero representative `u=a+i gamma`, with `a>0`, define

\[
r_c(u)=\frac{c-u}{c+u},\qquad
g_c(u)=\frac12\log\frac{(c+a)^2+\gamma^2}{(c-a)^2+\gamma^2}.
\]

Differentiating this elementary rational function gives the **exact optimal center**

\[
\boxed{c_{\rm opt}=|u|=\sqrt{a^2+\gamma^2}},\qquad
g_{\max}=\operatorname{artanh}(a/|u|).
\]

At large height, a fixed center has amplification exponent `g ~ 2ac/gamma^2`; an adapted center gives `g_max ~ a/gamma`. Thus the required coefficient order changes from **quadratic** to **linear** in height, before taking account of the increased prime-filter complexity. A dyadic set of centers captures a constant fraction of this optimum.

The paired uncertainty law is `log X_active ~ 2n/c`. Amplifying a pole while increasing `n/c` also activates a longer prime range: linear pole gain grows only as `X_active^(a/2)`, quadratic gain as `X_active^a`. Better geometric resolution is not, on its own, an RH proof.

**Sources:** [Cayley optimization](epoch33-euler-domain-positivity-2026-09-13/CAYLEY-CENTER-ESCAPE-OPTIMIZATION.md), [uncertainty law](epoch33-euler-domain-positivity-2026-09-13/CAYLEY-LAGUERRE-UNCERTAINTY-LAW.md).

### 2.2. **High-priority gold: the prime singular-inner Hardy semigroup** (D)

The adaptive generalized-Laguerre prime-power generating function is *exactly*

\[
\boxed{S_{m,c}(z)=\exp\left[-c\log m\,\frac{1-z}{1+z}\right]}.
\]

It is a norm-one singular inner function. The multiplication and Gram laws are

\[
\boxed{S_{m,c}S_{n,c}=S_{mn,c}},\qquad
\boxed{\langle S_{m,c},S_{n,c}\rangle_{H^2}=e^{-c|\log m-\log n|}}.
\]

At the zero's Cayley point, `S_(m,c)(r_rho)=m^(-u_rho)`: the analytic evaluation is *the Dirichlet phase of that zero*. This is an exact three-way identity between multiplication of integers, Hardy-space geometry, and zeta's hypothetical spectral mode.

For the unit reproducing kernel `khat` at the optimally centered off-line point and the span of prime-power filters with `m<=X`, the packet derives the nonasymptotic projection bound

\[
\|P_{\mathcal P_{X,c}}\widehat k\|^2
\le
\frac{\frac{2a}{c+a}\sum_{\substack{m\le X\\\Lambda(m)>0}}m^{-2a}}
{1-(M-1)e^{-c\log(1+1/X)}},
\]

provided the denominator is positive; `M` counts the active prime powers. For **any fixed `B>0`** and `X(c)=(log c)^B`, this upper bound tends to zero. Therefore the distance from the normalized evaluation kernel to the growing prime span tends to **one**. The corresponding dual unit Hardy vector annihilates every active prime filter while retaining large evaluation at the hypothetical off-line point.

**This is an exact mathematical theorem in its Hardy-space model.** It is not yet a completed trace contradiction: a cone-preserving separator, truncation/tail compatibility, and competitor-zero cancellation are separate obligations. The singular-inner and reproducing-kernel ingredients are classical; the exact arithmetic packaging and application are the portion needing scholarly novelty comparison.

**Source:** [Prime singular-inner Hardy geometry](epoch33-euler-domain-positivity-2026-09-13/PRIME-SINGULAR-INNER-HARDY-GEOMETRY.md).

### 2.3. Exact finite prime *and* archimedean null channel (D)

For a finite coefficient block of length `J+1`, form one row for each of `M` active prime powers, using `(-1)^(n+j)L_(n+j)^(-1)(2c log m)`. Add the **entire deterministic archimedean coefficient vector** as one more row. This forms an `(M+1) x (J+1)` matrix `W`.

Whenever `J>=M+1`, **rank-nullity guarantees a nonzero kernel vector** annihilating the active prime filters and the archimedean row simultaneously. Choosing the cutoff beyond the Laguerre turning point makes the remaining prime tail exponentially small in the specified asymptotic regime. The archimedean growing mode has phase zero; at the optimal center a hypothetical off-line pole mode has a quarter-turn phase, yielding an asymptotic angle-separation result in the fixed-sector model.

This matters because the separate `s=1` pole of the arithmetic split would otherwise overwhelm the intended off-line witness. **However, a linear null vector is not automatically a PSD/Weil-positive test**, and the fixed-sector pole-survival result must not be promoted to uniform moving-sector cancellation.

**Sources:** [augmented null channel](epoch33-euler-domain-positivity-2026-09-13/AUGMENTED-ARITHMETIC-NULL-CHANNEL.md), [archimedean modes](epoch33-euler-domain-positivity-2026-09-13/ARCHIMEDEAN-GEOMETRIC-MODES.md), [finite-prime stripper](epoch33-euler-domain-positivity-2026-09-13/FINITE-PRIME-NULLSPACE-STRIPPER.md).

### 2.4. Prime shifts and exact off-line quartet bilinear form (D/N)

Under the Paley–Wiener/Laplace model, `S_(m,c)` is multiplication by `e^(-c log(m) s)`, hence a **right shift** by the arithmetic time `t_m=c log m`. Prime terms become autocorrelation samples of the time-domain test. At the same time, the symmetric quartet form simplifies to

\[
\boxed{Q_u(f)=2\Re[F(u/c)F(-u/c)]}.
\]

The Cayley weights cancel exactly. For sufficiently localized *ideal* two-lobe test functions, the support-difference set can avoid every prime-power shift while retaining a negative quartet response. But the completed explicit-formula split also contains an artificial `s=1` archimedean pole, whose Cayley escape exceeds that of any nontrivial off-line zero. Suppressing **all** prime shifts without the main-term compensation is therefore not a proof strategy.

The surviving precise target is a prime autocorrelation designed to **cancel the `s=1` mode while retaining a detectable quartet**. This is a concrete arithmetic/analytic design problem, not a slogan about prime cancellation.

**Source:** [Epoch 39 Paley–Wiener prime shift](epoch39-paley-wiener-prime-shift-2026-09-14/README.md).

### 2.5. Prime-side Stieltjes peeling and a derivative-free falsifier (D/N)

The functional-equation quotient `xi(s)=F(s(1-s))` folds a zero `rho` to `tau_rho=rho(1-rho)`. Define for `x>0`

\[
h(x)=-F'(-x)/F(-x)=\sum_\rho\frac1{x+\tau_\rho}.
\]

At `sigma=(1+sqrt(1+4x))/2 >1`, `h(x)=xi'(sigma)/((2sigma-1)xi(sigma))`, so each real evaluation lies in the absolutely convergent Euler domain. For `eta>0`, an exact reciprocal finite-difference identity gives

\[
\boxed{\frac{(-1)^n\Delta_\eta^n h(x)}{n!\eta^n}
=\sum_\rho\frac1{\prod_{j=0}^n(x+\tau_\rho+j\eta)}}.
\]

Under RH every summand is positive. Thus **one rigorously negative finite-difference value disproves RH**, with no direct high-order numerical differentiation. Certified subtraction of known nearer quotient zeros creates a residual detector aimed at an unresolved radial shell.

The separate masking theorem explains why subtraction is load-bearing: if a real nearer shifted pole has distance `s` and a distant conjugate pair has radius `r`, a real pole of multiplicity `M>=2s/r` can keep **all** raw derivative signs nonnegative despite that nonreal pair. This is an exact generic counterexample to the unpeeled all-orders test, not a counterexample to the correctly stated peeled construction.

The archived resolution calibration combines the published verified height `3 x 10^12` with the method's intrinsic scales: a fixed-base reciprocal/Li e-fold costs more than `1.8 x 10^25` orders; even the ideal peeled prime-Stieltjes phase needs more than approximately `4.71 x 10^12` orders for an exception beyond that *published reference frontier*. Thus the next valuable theorem must **compress** infinite-order information, not enumerate orders blindly.

**Sources:** [finite-difference arithmetic falsifier](prime-stieltjes-peeling-2026-09-13/FINITE-DIFFERENCE-ARITHMETIC-FALSIFIER.md), [fixed-base masking theorem](prime-stieltjes-peeling-2026-09-13/FIXED-BASE-MASKING-NOGO.md), [height-resolution calibration](prime-stieltjes-peeling-2026-09-13/VERIFIED-HEIGHT-RESOLUTION-BARRIER.md).

## 3. Zero-side spectrum: quartets, moment reconstruction, and determinant blindness

### 3.1. Rank-four defect and generic dominant quartet (D/C)

In the Toeplitz/Weil test formulation, a symmetric off-line quartet induces a rank-four `J`-Gram defect with **two positive and two negative directions** in the stated nondegenerate degree regime. Near collision of two quartets, the newly born small eigenvalues scale quadratically in their separation; the high-dimensional test is controlled by a small, badly conditioned feature space.

At a Cayley center `c`, the positive escape exponent obeys

\[
\tanh g_c(a+i\gamma)=\frac{2ac}{c^2+a^2+\gamma^2}.
\]

Two **distinct geometric quartets** can tie in escape at at most one positive center: equality reduces to a linear equation in `c²`. There are countably many such pairwise exceptional centers. If RH is false, the maximal positive escape at a generic center is attained by **one geometric quartet**, though its multiplicity and its quantitative gap to the runner-up still matter. The paper's countable exceptional set is a qualitative isolation tool, **not** a uniform separation margin for an adaptive moving center.

**Sources:** [generic-center theorem](epoch38-cayley-dominant-cluster-2026-09-13/GENERIC-CENTER-UNIQUE-DOMINANT-QUARTET.md), [rank/inertia atlas](RH-L10-MATHEMATICAL-ATLAS-2026-10-27.md), [cluster floor no-go](method-obstructions/UNIFORM-CLUSTER-FLOOR-NOGO.md).

### 3.2. Rectangular Schur sensitivity has a hard occupancy cap (D)

The spectral coefficient determinants are rectangular Schur evaluations `D_(r,k)=a_0^r s_((r^k))(alpha)`. Every semistandard tableau of an `r`-column, `k`-row rectangle has `rk` boxes and can use any one variable at most `r` times. Hence for positive vectors `x,y`, with the absolute coordinate log-distortions sorted decreasingly,

\[
\boxed{\left|\log\frac{s_{(r^k)}(x)}{s_{(r^k)}(y)}\right|
\le r\sum_{j=1}^k\delta_j^*.}
\]

Consequently a **fixed finite number of bounded multiplicative spectral perturbations disappears from the `rk`-normalized leading Schur free energy** as `k -> infinity`, even when it remains present in exact signs or finite-rank corrections. The corresponding angular criterion bounds each tableau monomial's phase by the **top-`k` sum** of angular deviations. This explains why a bulk limit or bounded determinant-order battery cannot by itself decide the presence of a single exceptionally located zero.

**Sources:** [top-`k` distortion](top-k-schur-distortion-2026-09-12/README.md), [top-`k` angular positivity](auxiliary-theorems/top-k-angular-schur-positivity.md).

### 3.3. The finite spectrum is reconstructible from *values*, not sign prefixes (D/N)

The exact Möbius bridge between folded quotient zeros and determinant parameters is

\[
\boxed{y=\frac\alpha{1+\alpha}=\frac1{4\tau}},\qquad
\boxed{\alpha=\frac y{1-y}}.
\]

The Hausdorff lattice becomes `H_(n,q)=4 sum_j y_j^(n+1)(1-y_j)^q`. Its `q` axis contains no independent *numerical* information beyond the boundary row, because it is an ordinary finite-difference transform. If the spectrum has known finite size `m`, its first `m` boundary **values**, plus `a_0`, determine its polynomial and hence all coefficient Toeplitz minors by Newton identities. In contrast, arbitrary finite collections of Hausdorff/Schur **signs** can remain positive after a sufficiently small off-real conjugate perturbation. Finite sign batteries do not characterize the full positive-real spectral cone in this generic class.

Quantitatively, if the finite spectral atoms lie in `[eta,1-eta]` and have pairwise spacing at least `Delta`, inversion magnifies boundary moment errors by a factor bounded in the packet by

\[
C_m(\eta,\Delta)=\frac{(2-\eta)^{m-1}}{\Delta^{m-1}},
\]

before the additional Möbius and Schur sensitivity factors. Therefore simply increasing the number of moment samples can produce **exponential sensitivity to node crowding**. The infinite RH problem requires a zeta-specific tail-controlled reconstruction result rather than uncontrolled finite Prony inversion.

**Sources:** [Möbius bridge](hausdorff-schur-mobius-bridge-2026-09-12/README.md), [finite-prefix boundary](method-obstructions/finite-prefix-reconstruction-boundary-2026-09-14.md), [conditioning theorem](finite-hausdorff-schur-conditioning-2026-09-12/README.md).

### 3.4. Finite symmetric zero configurations obey exact moment rigidity (D)

Compare `Q` off-line reflection quadruples `1/2 +/- d_j +/- i t_j` with `2Q` critical-line conjugate pairs, equal in total cardinality. If the first `2Q` raw even-power moments agree, centering and Newton identities force equality of the two multisets of squared shifted ordinates. The critical-line squares are nonnegative real; `(t_j +/- i d_j)^2` cannot have that property for a genuine off-line displacement. Thus

\[
\boxed{d_1=\cdots=d_Q=0.}
\]

This is an exact **finite equal-cardinality rigidity lemma**, not a statement that zeta zeros satisfy the comparison moment hypothesis or that finitely many arbitrary xi samples prove RH.

**Source:** [general-`Q` moment rigidity](FINITE-MOMENT-RIGIDITY-GENERAL-Q.md).

## 4. Theta and Newman heat dynamics: one physical event, several detectors

### 4.1. A certified theta inequality is precisely a Stieltjes derivative rung (I/D)

For `F(y)=xi(1/2+sqrt(y))/xi(1/2)` and `G(y)=2F'(y)/F(y)`, the real-rootedness/RH formulation makes `G` a Stieltjes transform of critical-line zero squares. The first derivative at the origin is

\[
\boxed{G'(0)=\frac{m_0m_4-3m_2^2}{6m_0^2}}.
\]

The historical exact-rational theta-kernel program reports

\[
\boxed{3I_2^2-I_0I_4\in
[3.144319836807\cdot10^{-4},5.675693447454\cdot10^{-4}]},
\]

with positive lower endpoint. The exact normalization makes that **the first Stieltjes derivative-sign condition `G'(0)<0`**. This is an identification of a recorded certificate, not a fresh cold replay of the script; higher derivative/Hankel signs in that packet are still numerical reconnaissance unless independently enclosed.

The first-term quartic theta density also has an exact gamma-law change of variables: `Y=pi X^4 ~ Gamma(1/4,1)`, giving `Disp(X²)=Gamma(1/4)^2/(4 Gamma(3/4)^2)-1 = 1.188439615... < 2`. This is a sound explicit shape calculation, not a theorem for the full theta sum. The all-order Laguerre heat-transport identity `(∂_t+∂_x²) L_n=2L_(n+1)` organizes local positivity certificates but does not supply global PTS by itself.

**Sources:** [Epoch 43 bridge](epoch43-stieltjes-theta-bridge-2026-09-14/README.md), [theta certificate outputs](theta-kernel-certificates/CERTIFIED-OUTPUTS.md), [quartic gamma bridge](gamma-theta-quartic-bridge/README.md), [heat transport ladder](laguerre-heat-transport-hierarchy-2026-09-12/README.md).

### 4.2. Critical values divided by squared zero gaps form a monotone heat observable (D)

For adjacent real simple zeros `x_j<x_(j+1)` of a real-rooted heat solution with justified zero-sum identities, let `c_j` be the critical point between them, and define

\[
\boxed{R_j=\frac{|H_t(c_j)|}{(x_{j+1}-x_j)^2}}.
\]

Its logarithmic derivative is a sum of explicitly nonnegative contributions. The nearest-pair term factors as

\[
\frac1{a^2}+\frac1{b^2}-\frac8{(a+b)^2}
=\frac{(a-b)^2(a^2+4ab+b^2)}{a^2b^2(a+b)^2}\ge0,
\]

and every **exterior-zero** term is strictly positive. Thus `R_j` is nondecreasing in the finite-polynomial setting and strictly increasing if an exterior-zero contribution is present, including the relevant infinite real-zero situation under the stated convergence assumptions. A two-zero quadratic heat polynomial makes `R_j` constant, so an unqualified strictness statement for *every* finite polynomial would be false.

**Source:** [critical-value/gap monotonicity](ZERO-GAP-CRITICAL-VALUE-MONOTONICITY.md).

### 4.3. Conditional Newman collision census and Hermite scaling (C)

Suppose hypothetically the Riemann de Bruijn–Newman constant satisfies `Lambda>0`. Published positive-time high-zero control, strip bounds and compactness force at least one **finite multiple real zero** of `H_Lambda`. The Riemann theta kernel also gives `H_t(0)>0`, so threshold collision sites occur in nonzero pairs `+a,-a`. There are only finitely many threshold multiple sites under the same positive-time high-zero inputs.

At a zero of multiplicity `m`, backward heat evolution `delta=Lambda-t` gives the universal local Hermite profile

\[
\boxed{x_\xi(Lambda-\delta)=a+2i\xi\sqrt\delta+O(\delta)},
\]

where `xi` runs through the real roots of the physicists' `H_m`. Counting the nonreal branches globally near a hypothetical positive threshold yields

\[
\boxed{N_*(t)=4\sum_{a>0}\left\lfloor\frac{m_a}{2}\right\rfloor}.
\]

The mod-four aspect is consistent with the elementary evenness/reality quartet symmetry; the useful stronger content is the **site/multiplicity census** and its dependence on a *complete* near-threshold zero inventory. It is not an observed count for the actual Riemann heat family.

**Sources:** [finite attainment](positive-newman-threshold-finite-multiple-zero-2026-09-12/README.md), [Hermite order barrier](multiple-newman-collision-hermite-order-barrier-2026-09-12/README.md), [collision census](newman-threshold-nonreal-jump-quantization-2026-09-12/README.md).

### 4.4. Determinant order escapes; Hausdorff has a cubic neutral ridge (C)

Transport the near-collision zero `x=a+2i xi sqrt(delta)` to the coefficient spectral coordinate `alpha=1/x²`. Its angular displacement is

\[
\theta_{a,\xi}=\frac{4\xi}{a}\sqrt\delta+O(\delta).
\]

Sum the positive Hermite roots at every positive collision site: `S_m=sum_(xi>0) xi`, `mathcal S=sum_a S_(m_a)/a`. In the repository's rectangular-Schur phase criterion, all consecutive determinant orders below the **sufficient positivity barrier** satisfy

\[
\boxed{r<\frac{\pi}{8\mathcal S\sqrt\delta}(1+O(\sqrt\delta))
\implies D_{r,k}>0\text{ for every shift }k}.
\]

Therefore a *possible* negative determinant is forced to increasing order `r=Omega(delta^(-1/2))`. This **does not** assert negativity at the boundary or an asymptotic for the *actual* first negative minor.

The Hausdorff lattice atom at a heat zero `x` is

\[
K_{n,q}(x)=4\frac{x^{2q}}{(1+x^2)^{n+q+1}}.
\]

Its full logarithmic derivative vanishes at `x=a` exactly on the **characteristic slope**

\[
\boxed{q=a^2(n+1)}.
\]

For a single positive collision site, the nearest-integer ridge `q=round(a²(n+1))` cancels the leading `O((n+1)sqrt(delta))` phase and gives a **guaranteed positive region** whenever `(n+1)delta^(3/2)->0`. Thus the order barrier becomes *cubic* in the physical square-root collision variable: `n=o(delta^(-3/2))`.

For an exact double collision, write `H_Lambda(x)=(x-a)^2 G_a(x)`, `beta_a=G'_a(a)/G_a(a)`. The cubic ridge phase coefficient is

\[
\boxed{C_a=\frac{4\sqrt2}{3}\left(
\frac{6\beta_a}{1+a^2}
-\frac{5a^2+1}{a(1+a^2)^2}\right)}.
\]

The background field `beta_a` is also the order-`delta` drift of the collision center. If `C_a=0`, an exact resonance condition on the surrounding threshold zero lattice, the packet derives a **fifth-order** ridge phase and the deeper sufficient positivity regime `n=o(delta^(-5/2))`. This resonance is *not* claimed to occur for Riemann's theta kernel.

For distinct simultaneous collision sites `a_j`, a single Hausdorff slope cannot cancel all first-order phases. Defining `c_j=a_j²`, `w_j=xi_j/[a_j(1+a_j²)]` for the largest positive Hermite root, the exact weighted minimax compromise is

\[
\boxed{\kappa=\max_{i<j}\frac{w_iw_j}{w_i+w_j}|c_i-c_j|},
\]

positive when there are at least two distinct positive sites. This is a sharp **detector-conditioning dichotomy**: one site has a cubic neutral ridge; several distinct sites force residual first-order phase.

**Sources:** [global determinant escape](positive-newman-threshold-global-order-escape-2026-09-12/README.md), [cubic characteristic ray](newman-hausdorff-characteristic-ray-cubic-delay-2026-09-12/README.md), [back-pressure coefficient/resonance](newman-hausdorff-backpressure-cubic-constant-2026-09-12/README.md), [multisite minimax](newman-hausdorff-multisite-minimax-2026-09-12/README.md).

### 4.5. **Third-pass find: smooth positive kernels do not force unique collisions** (N)

The explicit Gaussian-mixture kernel

\[
\boxed{W(u)=\tfrac12\varphi(u)+\tfrac14\varphi(u-2)+\tfrac14\varphi(u+2)}
\]

is smooth, strictly positive, even, rapidly decreasing and normalized. Its exact heat-deformed Fourier transform for `t<1/2` is

\[
\boxed{H_t(z)=\frac{e^{-z^2/[2(1-2t)]}}{2\sqrt{1-2t}}
\left[1+e^{4t/(1-2t)}\cos\frac{2z}{1-2t}\right]}.
\]

At `t=0`, `H_0(z)=e^(-z²/2)cos² z`, so **infinitely many distinct real sites collide simultaneously, each doubly**. For `t>0` within the domain all zeros are real and simple; for `t<0` there are no real zeros. This is an exact counterexample to any claim that positivity, smoothness, even Fourier structure and the de Bruijn heat equation force a unique threshold collision.

Its significance is **method adjudication**: any uniqueness theorem for the *actual* Riemann heat kernel must use further theta-specific structure. Generic smooth positive-kernel arguments are insufficient.

**Source:** [smooth positive simultaneous-collision no-go](smooth-positive-kernel-simultaneous-collision-no-go-2026-09-12/README.md).

## 5. A compact dependency diagram

```mermaid
flowchart TD
  A["EM4 / rational box inequalities"] --> B["136 continuum certificates"]
  B --> C["Lean band and height composition"]
  D["Euler primes / Laguerre filters"] --> E["Hardy prime span / null channels"]
  E --> F["Arithmetic-compatible positive test"]
  G["Off-line zero quartets"] --> H["Schur / Hausdorff detector sensitivity"]
  I["Newman heat collision"] --> H
  H --> F
  J["Theta moments / Stieltjes signs"] --> K["All-order dynamics or rigidity"]
  K --> F
```

The missing universal arrows are **not** quietly declared proved. The bounded-height certificate chain terminates at a bounded-height theorem when formal composition closes. The spectral and theta chains still need **arithmetic-compatible, all-height or all-order control** of hypothetical exceptions.

## 6. Novelty and research magnitude: a disciplined paper queue

| Candidate mathematical write-up | Exact centerpiece | Prior-art boundary | Status / next serious gate |
|---|---|---|---|
| **Arithmetic singular-inner Hardy geometry** | `S_m S_n=S_mn`, exact Gram, polylog prime-span separation | Hardy shifts, singular inner, Dirichlet phases classical | **D:** strongest standalone synthesis; independent theorem/proof review and historical search. |
| **Newman-to-Schur/Hausdorff conditioning** | Hermite square-root map; `delta^-1/2`, `delta^-3/2`, conditional resonant `delta^-5/2`; multisite minimax | Heat Hermite scaling and moment criteria classical | **C:** unify assumptions, confirm Schur phase budgets and infinite spectral limits, referee-level novelty search. |
| **Prime-side quotient resolvent peeling** | Exact arithmetic finite difference, residual-pole subtraction, all-order masking no-go | Stieltjes transforms and finite differences classical | **D/N:** executable certificate with pole-tail control and exact prime evaluations. |
| **Critical-value/gap heat monotonicity** | `R=|critical value|/gap²`, explicit nonnegative derivative | Classical zero ODE and log-derivative identities | **D:** standalone portable note, distinguish strict/non-strict cases. |
| **Finite Schur/moment rigidity and conditioning** | top-`k` occupancy, inverse-Vandermonde bound, Newton equal-cardinality rigidity | Schur tableau/Prony/Newton theory classical | **D:** package as quantitative finite-spectrum transfer results, seek infinite-tail theorem. |
| **Theta-Stieltjes first certified rung** | `G'(0)` exactly the old rational theta inequality | Stieltjes RH criteria classical | **I/D:** rerun exact-rational code and extend to rigorous higher Hankel signs. |
| **Smooth-kernel collision counterexample** | Gaussian mixture with infinitely many simultaneous double-zero sites | Gaussian heat transforms elementary | **N:** strong negative control for broad PTS uniqueness arguments. |
| **Paley-Wiener quartet identity** | `Q_u(f)=2 Re(F(u/c)F(-u/c))`; shifts at `c log m` | Paley–Wiener/explicit formula classical | **D/N:** main-term-compatible prime autocorrelation design. |
| **Historical 67.301545% simple-zero candidate** | Seven-point inequality and two large interval-grid traversals | Montgomery–Taylor and 2026 seven-plus-point work | **E:** independent Arb/python-flint replay and expert comparison; not the current record. |

**Historical priority is not certified by a negative search.** The repository's theorem papers already credit relevant classical inputs: de Bruijn/Newman, Rodgers–Tao, Polymath 15, Ki–Kim–Lee, Stieltjes/Hausdorff, Schur/total positivity, Prony inversion, Paley–Wiener and Laguerre theory. The *exact combinations, constants, proof objects and source receipts* are the appropriate units for an external novelty court.

## 7. Exact research work to complete next

1. **Cold-compile the finite-height formal chain:** import one-center Taylor interpolation into Lean; replay 136 rational projection and 136 remainder proofs; discharge 36 band premises; compile final height-14 statement with a pinned toolchain and explicit axioms.
2. **Publish a math-only Hardy theorem packet inside the private vault:** complete proof of singular-inner semigroup/Gram/angle theorem, a portable finite-dimensional example, and a positive-cone compatibility lemma or explicit counterexample.
3. **Referee the Newman conditioning cluster as one paper:** verify all local Hermite constants, distinguish safe barriers from actual sign failures, justify the infinite Schur and Hausdorff limit interchanges, and formulate a single hypothesis ledger for the double-site, multi-site and resonant cases.
4. **Build the prime-Stieltjes executable falsifier:** exact prime-side sample enclosures, rigorously verified low-zero subtraction, certified remainder/tail, and a model off-line-pair positive control plus a masked negative control. Avoid the impossibly large naïve all-order scan.
5. **Seek one genuine all-height/all-order invariant:** zeta-specific theta-kernel uniqueness/collision exclusion; uniform positive arithmetic separator; or a tail-controlled infinite spectral reconstruction theorem. These are possible routes to new RH-strength mathematics, not existing conclusions.
6. **Run the external novelty court at theorem resolution:** compare exact source statements and proof hypotheses to primary papers; log exact matches, partial overlaps and unsettled priority separately.

## 8. Archival declaration

This chapter is a **thematic map of mathematics already preserved in the private RH vault**, plus the explicitly identified third-pass cross-connections. It does not claim that all cited paperlets were independently reproduced in this synthesis. In particular:

- The 136 one-center continuum tests are exact-rational custom audit results, not a newly checked unconditional Lean gluing theorem.
- Recorded `CLEAN` Lean artifacts must be matched to their specific theorem and checker receipts.
- A conditional positive-Newman-threshold theorem does not assert that the threshold is positive.
- Schur/Hausdorff *positivity barrier* estimates do not locate an actual first negative witness.
- Finite spectral reconstruction does not resolve the infinite zeta tail.
- Generic counterexamples restrict broad proof methods; they do not describe the actual Riemann theta kernel.
- The historical simple-zero numerical candidate has its own verifier and external-priority gate.

**Bottom line:** the mathematical asset is a tightly linked exact-certificate, prime-Hardy, spectral-sensitivity and theta-heat research program. Its strongest uncommon feature is that it does not just accumulate positive tests: it proves where tests are insensitive and translates those limitations across representations. That is the coherent mathematics worth preserving, testing, and bringing to expert readers.
