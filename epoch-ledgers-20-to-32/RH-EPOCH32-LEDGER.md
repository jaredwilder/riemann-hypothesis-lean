# RH — EPOCH 32 LEDGER: NOISE STRIPPER / DEFECT ANNIHILATOR (absolute rounds 1098–1197)

`TARGET_VERDICT: OPEN.` Nothing in this epoch establishes a fact about the location of any zeta zero.
Evidence root: `oracle/evidence/rh-noise-stripper/`. Kernel receipts: `oracle/frontier_formalizer/cable/receipts/rh-ns-*`.
Prior art for every construction below: **UNKNOWN, not cleared** (noveltyforge acquisition failed, W62).

## 1. Kernel-sealed statements (all axioms `Classical.choice, Quot.sound, propext`, no admissions)

| receipt | statement |
|---|---|
| rh-ns-odd-quartet-annihilation-k1 | odd weight kills every quartet |
| rh-ns-line-annihilation-forces-odd-gap1b | entire h with h(iy)+h(-iy)=0 on R is odd (identity theorem) |
| rh-ns-line-rigidity-k5b | two entire weights agreeing on line pairs agree on every quartet |
| rh-ns-weil-split-orbit-k3 | Re(x conj y + y conj x) = |x|^2+|y|^2-|x-y|^2 (per-orbit Weil split) |
| rh-ns-modulated-odd-sign-k13 / rh-ns-detuned-quartet-sign-k13t | quartet contributes -4 Re P(z)^2 to a tuned odd window |
| rh-ns-defect-kernel-rank3-split-d14b | 2(cosh(a(u-v))-1) = 2cosh cosh - 2 sinh sinh - 2 |
| rh-ns-sinh-odd-orthogonal-k21, rh-ns-sinh-square-integral-gap2b | odd orthogonalities; int sinh^2 = sinh(2aL)/(2a) - L |
| rh-ns-defect-eigen-equation-k21 | sinh(au) is an exact eigenfunction, eigenvalue -(sinh(2aL)/a - 2L) |
| rh-ns-defect-inertia-core-k22 | c ⟂ s ≠ 0 gives a strictly negative defect direction |
| rh-ns-cone-reduction-sylvester-k60b | det(1 + tVJV*) = det(1 + tV*VJ): defect cone reduces to a 2m×2m J-Gram |
| rh-ns-local-hankel-quartet-negative-k27 | conjugate pair xi ± ia gives Hankel value -2a^2 < 0 |
| rh-ns-heatflow-p2-rate-k30 | power-sum rate dp_2/dt = 2n(n-1) (n = 3 sealed) |
| rh-ns-second-moment-spread-d21 | order-2 matching forces horizontal spread sqrt(A/n) |
| rh-ns-one-window-certificate-k51 | W = legal - D, 0 ≤ legal ≤ G ⇒ D ≤ G - W |
| rh-ns-li-modulus-offline-k56 | |rho|^2 < |rho-1|^2 iff beta < 1/2 |
| rh-ns-lipschitz-norm-integral-d24 | ||cosh||^2 + ||sinh||^2 = sinh(2aL)/a |
| rh-ns-small-radius-floor-k71 | |sin(xi u)| ≤ |xi||u| and the summed Rayleigh comparison |
| rh-ns-trace-blindness-k72 | |cosh e^{i xi u}|^2 - |sinh e^{i xi u}|^2 = 1 |
| rh-ns-schur-floor-m1-k69c | scalar Schur floor: (c-s) - sqrt((c+s)^2-4x^2) ≤ -2(s - x^2/c) |
| rh-ns-isolated-stripper-closing-k25 | 0 ≤ legal ≤ 2π(1+L)SM, W = legal − 2S², π(1+L)M < S ⇒ W < 0 |
| rh-ns-two-negative-directions-k22 | m = 2 inertia instance: every nonzero combination of orthonormal cosh-orthogonal sinh vectors is a negative direction |
| rh-ns-weil-split-assembly-k3 | finite-sum Weil split: Re Σ(x conj y + y conj x) = Σ|x|² + Σ|y|² − Σ|x−y|² |

Receipt census: 31 files, 24 KERNEL_CHECKED, 7 KERNEL_FAILED, every failure with a checked successor.

## 7. Next mission (one)
Prove a uniform lower bound on the negative spectrum of the 2m×2m J-Gram G·J of an off-line cluster in the regime aL ≥ 4 (target: ≥ 1e-2 relative to the isolated eigenvalue, all m), starting from the scalar Schur floor (sealed) and the small-radius floor K71.

Masking floors measured (best-found, uncertified), certificate regime aL = 4, Lr = 2: m 2: 2.12e-1, m 3: 4.70e-2, m 4: 4.43e-2, m 6: 3.89e-2, m 12: 3.41e-2, m 24: 5.07e-2; aL = 8: m 6 1.59e-2, m 12 1.37e-2 (W85, W86, W87).

Typed failures kept on file: k60 (ordering), k5 (simp no-progress), d14 (rewrite), gap1 (side goals), gap2 (missing integral_cosh), k13t-free.

## 2. No-go theorems (LEVEL A)

- **K1/K5 Line rigidity.** No linear functional with an entire weight — the whole explicit-formula class — can annihilate critical-line configurations without annihilating every quartet.
- **K7 Finite analytic compression no-go.** ξ·q keeps the functional equation, reality and order 1, and hides a quartet of displacement a at height Y from every certificate reading heights ≤ H to precision ε once Y ≳ a·sqrt(2/ε).
- **K9 Finite-move rigidity.** Two Dirichlet series with a common gamma factor cannot have zero sets differing by a nonempty finite set.
- **K32 Tail no-go without multiplicativity.** Davenport–Heilbronn mod 5 (off-line zero 0.808517 + 85.699348i, receipt W26) satisfies every hypothesis that uses coefficients + functional equation + finite data; any tail theorem must use the Euler product.
- **K35 What Λ ≥ 0 buys.** It caps the tuned prime side at e^L against a defect e^{2aL}: only the trivial half-plane.
- **K49 Kronecker no-go.** No height-uniform bound e^{(1/2-δ)L} on the tuned prime side exists; the correct target is C·S·L·log Y.
- **K56 Li peeling no-go.** Exact peeling of certified zeros leaves the defect onset index at order g^2/a.
- **K72 Trace blindness.** Multiplication-weighted traces of the defect cone are cluster-independent.
- **K31 Prior-art collapse.** The local Hankel null channel is Hermite–Sylvester; its heat-flow monotone is Pólya–de Bruijn.

## 3. Constructions (LEVEL B / C, isolated defects)

- **K3 Weil split.** W = E − D/2 with D an exact nonnegative line-null defect.
- **K21 Exact defect eigenpair** (kernel-sealed).
- **K22/K60 Defect inertia and exact 2m×2m reduction** (sealed cores).
- **K25 Unconditional isolated stripper.** A zero at displacement a makes the Weil form of sinh(au)e^{-iYu} on [−L, L] negative once sinh(2aL)/(2a) − L > π(1+L)M(Y); support of order (log log T)/a. Real-ordinate slack 17–35× (W20); positive control on Davenport–Heilbronn (W27).
- **K41 Far-sector control** by tapered windows (ratio 3.6e-3 at T = 1e12, W38).
- **K52 First prime-only window exclusion** of an isolated a = 0.3 quartet at Y = 5000.2, L = 9, primes < e^18 (W58, W60).
- **K69 Schur floor** |λ_min| ≥ 2 λ_max(S − X*C^{-1}X); **K71 small-radius floor** 1 − (rL)^2(m−1)(1+2L/||s_0||^2); **K68** certified single-partner floor ≥ 0.2026 (Lipschitz + grid).

## 4. Compression

No LEVEL D result. Every exact channel is window-local; the tail over heights requires the Euler product (K32, K34) and no multiplicative step is on file.

## 5. Exact remaining obstruction

A lower bound, uniform in partner count and arrangement, on the negative spectrum of the defect cone of an off-line cluster in the resolved sector m(rL)^2 ≳ 1. Best-found floors depend on aL at fixed Lr (K74): 5.7e-8 at aL = 1, 1e-4 at aL = 2, 1.6e-2 to 3.9e-2 at aL = 4 to 8 (m = 6); the certificate regime of K25 sits at aL ≳ 2–4. The masking direction is collective, invisible to member probes (K73), and cannot come from approximation distance by density (K70). A certified floor would give window-complete exclusion at polylogarithmic prime range (the former K66, retracted for using the aL = 2 floor); the tail over heights remains.

## 6. Retractions this epoch (each with its survivor)

W6, K13, XT1, K65 (scoped to aL = 2), K66, W24, W45, W54, K16, K17, K18, H1, H2, K28, K29, K36, K37, K38, D19, K40, K42, K44, K45, K46, K47, K53, K54, K63, K63M, BN22, R50, R59.
