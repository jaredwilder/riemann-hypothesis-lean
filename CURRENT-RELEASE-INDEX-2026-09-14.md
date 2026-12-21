# Current RH research release index — 2026-09-14

**Author:** Jared Wilder  
**Status:** canonical theorem / falsifier / audit index. **RH remains open.**

## Current RH-L09 research index · 27 October 2026

**Canonical private status: RH remains open.** The October archive ledger now contains **207 tracked RH claims, proofs, derivations and explicit open workstreams**, including 25 L09 additions, RH-183–207. [RH-L09 deep audit](RH-L09-DEEP-MATH-AUDIT-2026-10-27.md) · [seven fully preserved Lean source/receipt pairs](proof-packets/2026-10-27-l09/README.md).

| Mathematical item | Accurate result / exact domain | Proof grade |
|---|---|---|
| **Hardy: infinitely many critical-line zeros** | `hy_full_shot_5`: infinitely many `t:ℝ` with `ζ(1/2+it)=0`; correct plain-cosh moment limit and theta Fourier bridge. | **K-R archived CLEAN**; classical theorem, candidate formal milestone (RH-183–190). |
| **Strongest directly certified inclusive rectangle** | `zeta_ne_zero_low_277`: `1/2 ≤ Re(s) < 1` and `|Im(s)| ≤ 277/100` imply nonvanishing. | **K-R archived CLEAN**; critical-line boundary included (RH-191–193). |
| **Stronger analytically derived rectangle** | `1/2 ≤ Re(s) < 1`, `|Im(s)| ≤ 853/250 = 3.412`; exact monotonicity/endpoint integer proof. | **D**, based on L08 CLEAN EM4; standalone Lean compile pending (RH-201). |
| **Quantitative classical high-height bound** | `dvp_explicit_simple`: `|t| ≥ 2, σ > 1 - 1/(30000000 log|t|)` excludes zeta zeros. | **K-R archived CLEAN**; explicit constant, not historical best (RH-194–196). |
| **All-character Dirichlet zero-free region** | `nt_gen_1_all`, every nontrivial `χ ≠ 1`, now including quadratic `χ²=1`. | **K-R archived CLEAN**; constant depends on character (RH-197–198). |
| **Uniform distinct Dirichlet zero counts** | `nt_gen_3_unif`: 750 T log(NT) for right half; `nt_gen_3_full`: 1500 T log(NT) for primitive full strip. | **K-R archived CLEAN**; **distinct** zeros, not multiplicity (RH-199–200). |
| **Height-13.1 route and height-14 campaign** | Bands6–26 contain 25 CLEAN-labelled box sources spanning `3≤|t|≤13.1`; source replay and unconditional glue outstanding. 14 gluer itself takes 36 hypotheses; 21 of first 34 bands' box premises still missing; last two band glues absent. | **D/U, NOT certified** (RH-202–205). |
| **Separate right-edge shard run** | 101/102 CLEAN-labelled source shards for `σ≥9/10, |t|≤6`; cell46 at `123/32≤|t|≤63/16` missing. | **K-L/U**, not a global assembled theorem (RH-206). |

**Novelty placement:** these low finite zero-free rectangles are not historical record heights; formal proof engineering is the candidate contribution. The 1914 Hardy theorem is old mathematics, but an archived clean Lean implementation is substantial formalization work. OpenAI's formally stated 2026 global `Re(s)>7/8` bound is a separate contemporary comparator; no first-in-Lean claim is made without verification. **No RH solve is asserted or implied.**

---

## Archived RH-L08 research index · 27 October 2026

The September 2026 theorem index remains preserved below. The October RH archive now has **182 indexed mathematical findings, interfaces and workstreams** (RH-L08). Start with [README](README.md), the [new exact-math audit](RH-L08-DEEP-MATH-AUDIT-2026-10-27.md), and [22 frozen Lean source/receipt files](proof-packets/2026-10-27-l08/README.md).

| Priority | Finding and exact domain | Source / status |
|---|---|---|
| **1 · Fourth-order analytic bridge** | **½ ≤ Re(s) < 1, \|Im(s)\| ≤ 17/5 (= 3.4) ⇒ ζ(s) ≠ 0.** Two-slab rational proof from N=1 fourth-order criterion. | **D: rigorous analytic consequence, composite Lean compilation pending**, RH-173. |
| **2 · Certified full-width rectangle** | **½ < Re(s) < 1, 0 < Im(s) ≤ 2 ⇒ ζ(s) ≠ 0.** Nine exact rational boxes. | **K: recorded CLEAN**, `EM.rc_full_shot_2`, RH-167. |
| **3 · New general fourth-order engine** | Corrected finite arithmetic sum with 1/720 error coefficient, all N≥1. | **K: recorded CLEAN**, `EM.zeta_ne_zero_EM4`, RH-171. |
| **4 · Infinitude of critical-strip zeros** | The set of zeta zeros with 0 < Re(s) < 1 is infinite. **Not** a critical-line infinitude proof. | **K: recorded CLEAN**, `NT.nt_full_shot_2`, RH-175. |
| **5 · Zero-count bound** | Distinct zeta zeros in 0 < Re(s) < 1 and 0 < Im(s) ≤ T obey O(T log T); not multiplicity. | **K: recorded CLEAN**, `NT.nt_full_shot_1`, RH-174. |
| **6 · Dirichlet L transfer** | DVP for χ²≠1; infinitely many zeros for primitive non-principal χ; right-half distinct count O(T log T) for non-principal χ. | **Three recorded CLEAN** `NT.nt_gen_1/2/3`, RH-177–179. |
| **7 · RH frontier reductions** | RH iff no zeros for ½ < Re(s) < 1 and Im(s)>2; further DVP-carved restriction. | **K: recorded CLEAN equivalences**, RH-168. |
| **8 · Earlier low strip** | ½ ≤ Re(s) < 1, |Im(s)| ≤ 0.54; the earlier inclusive critical-line proof. | **K: recorded CLEAN** `EM.zeta_ne_zero_low2`, RH-157. |
| **9 · Unbounded-height DVP** | Classical zero-free right-edge region `ζ(s)≠0` for σ>1-c/log|t|, |t|≥2. | **K: recorded CLEAN**, pre-L08. |
| **10 · Height ~14 scan** | Numeric projected certificate checks and generated source shards. | **U/B; NOT proved**, RH-182. |

**Three statuses must remain separate:** recorded Lean CLEAN, mathematical deduction from a CLEAN theorem, and numerical proof-search target. **RH remains open.** Private status unchanged.

**Start here:** [RH-L08 main audit](RH-L08-DEEP-MATH-AUDIT-2026-10-27.md) · [RH-L08 proof packet](proof-packets/2026-10-27-l08/README.md) · [RH-L08 ledger](RH-NOVELTY-LEDGER-2026-10-27.md).


---

## 2026-10-27 addendum — Epochs 42–44 and proof/novelty audit

The original 2026-09-14 index below stopped at Epoch 41 although three same-date packets were subsequently present. They are now indexed here without rewriting the historical Epoch-41 record.

### Epoch 44 — Stieltjes heat-transport hierarchy

[`epoch44-stieltjes-heat-transport-2026-09-14/`](epoch44-stieltjes-heat-transport-2026-09-14/) derives, for `G=2F_y/F` with `F_t=2F_y+4yF_{yy}`,

\[
G_t=6G_y+4yG_{yy}+2G^2+4yGG_y,
\]

and the exact moments transport
\[
\dot\mu_n=2(n+1)\left(\sum_{k=0}^n\mu_k\mu_{n-k}-(2n+3)\mu_{n+1}\right).
\]
Every finite prefix depends on its next moment: no finite-rung sign induction follows from these equations alone. Infinite-tail control is open.

### Epoch 43 — theta/Stieltjes first-rung bridge

[`epoch43-stieltjes-theta-bridge-2026-09-14/`](epoch43-stieltjes-theta-bridge-2026-09-14/) connects `F(y)=\xi(1/2+\sqrt y)/\xi(1/2)`, `G=2F'/F`, and the theta first-rung certificate `3I_2^2-I_0I_4>0`. The latter is the strict sign `G'(0)<0` with matching normalization. The RH/Stieltjes equivalence is part of a broader *preexisting* reformulation literature; one certified first inequality is not the full hierarchy.

### Epoch 42 — Fejér–Riesz Toeplitz-PSD rank-one quotient

[`epoch42-fejer-riesz-toeplitz-cone-collapse-2026-09-14/`](epoch42-fejer-riesz-toeplitz-cone-collapse-2026-09-14/) proves that every PSD Hermitian test `Q` has a rank-one representative with identical trace against **all** Hermitian Toeplitz matrices. This is classical scalar Fejér–Riesz machinery applied to the specific adaptive-zeta optimization. **2026-10-27 correction:** the original polynomial coefficient convention missed a complex conjugation; its displayed equality failed on a `2×2` Hermitian example. The linked source is corrected with the exact test; the theorem remains valid. Arbitrary matrix annihilation `Q U=0` is not a Toeplitz-linear constraint and is not covered.

**For auditable scope, see [RH-NOVELTY-LEDGER-2026-10-27.md](RH-NOVELTY-LEDGER-2026-10-27.md)**, whose original September baseline tracked 104 source-specific items and whose **then-current RH-L07 version indexed 163** claims, interfaces and workstreams while separating Lean receipts, proofs, conditional findings, open tasks, errors, and prior art. This is a frozen baseline for the **next private RH drop**, not an announcement or public release.

---

## 0. Historical 2026-09-14 latest at initial index — Epoch 41: Blaschke separation

Start here:

`epoch41-blaschke-separation-2026-09-14/`

For right-half off-line centered zeros `u=a+i gamma`, the adaptive interior Cayley node is

\[
r_c(u)=\frac{c-u}{c+u}\in\mathbb D.
\]

The off-line zero sequence satisfies the Blaschke condition. For a fixed target `u_0`, classical model-space geometry gives the exact competitor-span distance

\[
\boxed{
\operatorname{dist}
\left(
\widehat k_{r_c(u_0)},
\overline{\operatorname{span}}\{\widehat k_{r_c(v)}:v\ne u_0\}
\right)
=
\Delta(u_0),
}
\]

where

\[
\boxed{
\Delta(u_0)
=
\prod_{v\ne u_0}
\left|\frac{u_0-v}{u_0+\bar v}\right|>0.
}
\]

The key identity is center-free:

\[
\left|
\frac{r_c(u)-r_c(v)}{1-\overline{r_c(v)}r_c(u)}
\right|
=
\left|\frac{u-v}{u+\bar v}\right|.
\]

Thus a fixed target's interior Hardy evaluation cannot be swallowed by the closed span of all distinct off-line competitor evaluations as `c->infinity`.

If the supremal horizontal displacement `A` is attained, the adaptive Cayley target eventually freezes to a fixed minimal-modulus `A`-quartet, so this separation is a fixed positive constant. If `A` is not attained, the target moves through zeros with `a_rho->A`, and the moving separation product may collapse.

**Claim ceiling:** this closes the one-sided/interior evaluation-angle problem only. A full PSD quartet-negative certificate also couples the reflected/outside Cayley mode. Finite-degree two-sided retention remains open.

## 1. Epoch 40 — adaptive dominant scale

`epoch40-adaptive-dominant-scale-2026-09-14/`

Assuming RH false and

\[
A=\sup_{\Re\rho>1/2}(\Re\rho-1/2)>0,
\]

an adaptive Cayley maximizer `u_c=a_c+i gamma_c` obeys

\[
\boxed{a_c\to A,\qquad |u_c|/c\to0,\qquad c g_c(u_c)\to2A.}
\]

At

\[
L=\frac{1+\epsilon}{2A}\log\log c,
\]

the **entire legal critical-line background** is negligible relative to the dominant target:

\[
\frac{E_{\rm legal}}{|\text{target}|}
\ll
\log\log c\,(\log c)^{-\epsilon+o(1)}\to0.
\]

The conservative Epoch-34 omitted-prime cutoff remains polylogarithmic.

The near-dominant off-line shell is thin in scaled Cayley score but can be vertically broad. `GENERIC-SCORE-SHELL-MASKER-NOGO.md` proves that fixed-width positive `sech`-type maskers lie inside this shell asymptotically, so generic zero geometry alone cannot close RH.

## 2. Epoch 39 — Paley–Wiener prime-shift coordinate

`epoch39-paley-wiener-prime-shift-2026-09-14/`

Prime filters become exact shifts by `c log m`, and a rank-one prime Toeplitz form is an autocorrelation sample. A complete off-line quartet becomes

\[
\boxed{Q_u(f)=2\Re(F(u/c)F(-u/c)).}
\]

All-prime support-gap annihilation is exact but kills the prime mechanism needed to cancel the stronger artificial `s=1` archimedean pole. Pole-subtracted scalar Euler positivity is also impossible: its inverse-Laplace measure is genuinely signed.

## 3. Epochs 38–37 — global dominance and endpoint bridge

Epoch 38 gives the fixed-center finite Cayley-dominant cluster and generic-center unique dominant quartet. Epoch 37 gives the exact adaptive-to-endpoint dictionary

\[
L=N/(2c),
\qquad
\Psi_N^{(k)}(2)\to i^kM_k.
\]

## 4. Epochs 36–35 — confluent and rank-four geometry

Epoch 36 gives the exact divided-difference/confluent hierarchy. Epoch 35 gives exact quartet rank four/inertia `(2+,2-)`, Finsler duality, the four-dimensional secular reduction, and kernel-reservoir/angle theorems.

## 5. Epochs 34–33 — PSD cone and arithmetic geometry

Epoch 34 gives the PSD Toeplitz coordinate and a uniform super-polynomial omitted-prime-tail theorem at the self-consistent cutoff. Epoch 33 gives the singular-inner prime semigroup and exact Hardy Gram law.

## 6. Epoch 32 — continuous cluster mechanics

Primary packets:

- `epoch32-cluster-renormalization-2026-09-13/`
- `epoch32-noise-stripper-adjudication-2026-09-13/`

They contain the continuous quartet/J-Gram model, legal-line Gallagher stripping, fixed-gap exposure, endpoint phase moments, endpoint asymptotics, coalescence safety, and generic masking no-gos.

## 7. Current terminal frontier

Closed or killed as independent blockers:

- adaptive coordinate mismatch;
- inactive prime tail;
- complete legal critical-line background at the dominant scale;
- fixed-center all-height off-line quantifier;
- generic coalescence / packet geometry;
- generic positive score-shell coercivity;
- scalar pole-subtracted Euler positivity;
- all-prime support-gap annihilation.

Current surviving problem:

\[
\boxed{
\begin{gathered}
\text{two-sided finite-degree quartet retention}\
+\text{actual zeta near-dominant shell}\
+\text{active Euler/archimedean PSD constraint}.
\end{gathered}}
\]

Epoch 41 compresses the one-sided off-line interpolation conditioning to the center-free scalar `Delta(u)`; the reflected/outside mode is now the explicit missing bridge.

\[
\boxed{\textbf{RH remains open.}}
\]

## 8. Prior-art discipline

Hardy/model spaces, Blaschke products, Herglotz/Caratheodory theory, Paley–Wiener theory, Laguerre bases, Bernstein theory, zero-density estimates, finite-rank Toeplitz/Vandermonde factorization, Finsler/S-lemma optimization, and standard perturbation theory are parent mathematics and are not claimed as new.

The estate-specific objects are their exact adaptive-zeta specializations, cross-coordinate identities, and falsifiers. Historical priority for those narrower formulations remains unverified.
