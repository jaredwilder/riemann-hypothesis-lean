# The night of 2026-10-28/29: the Nicolas route to RH, built in the kernel

Research by **Jared Wilder**. Private. **The Riemann Hypothesis remains OPEN.**

Every `.lean` file below was sent to the Lean 4 kernel (Mathlib v4.31) through `python -m oracle.sequitur attack --shoot`.
Its kernel log sits beside it as `<file>.fire.log`. **"std axioms"** means the log prints
`depends on axioms: [propext, Classical.choice, Quot.sound]` and nothing else: no `sorry`, no new axiom.
Every grade in [`MANIFEST.tsv`](MANIFEST.tsv) (58 files, sha256 each) was read from that log, not written by hand.

| grade | files |
|---|---|
| KERNEL-LOG std axioms | **42** |
| KERNEL-LOG sorryAx (whole-problem shots, NOT YET) | 6 |
| UNFIRED (the kernel pool went down at shutdown) | 3 |
| DATA (measurement, not proof) | 5 |
| NOTES (the two agents' shot-by-shot logs) | 2 |

---

## 1. Where RH stands after tonight, in the kernel

```
RiemannHypothesis
  ⇐ (RM43)  [ ∀ x ≥ 3, NicolasHolds x ]   ∧   transfer
               (this is RH itself; data:            transfer      ⇐ ExcessLink        (RM55c)
                holds at every prime ≤ 10⁷)         ExcessLink    ⇐ MertensExcessSign  (RM55c)
                                                    ¬RH ⇒ θ(x) − x > C·x^(1/2+ε) for every C   (RM55c, proved)
```

`NicolasHolds x` is Nicolas' inequality `e^γ · log θ(x) < ∏_{p ≤ x} p/(p−1)`. `ExcessLink` says: wherever θ(x) − x
beats K·x^(1/2+ε), Nicolas fails at x. `MertensExcessSign` says: at those points,
`log ∏_{p ≤ x} p/(p−1) ≤ γ + log log x`. These are the exact Lean definitions in
[`rh-reductions/RM55c_mertens_excess.CLEAN.lean`](rh-reductions/RM55c_mertens_excess.CLEAN.lean).

**What is still open on this route:** MertensExcessSign. It needs (a) Mertens' third theorem with the exact
constant γ, in Abel form with an explicit tail ∫ₓ^∞ (θ(t) − t)(…) dt, and (b) control of that tail at the chosen x.
Under ¬RH, θ(t) − t oscillates, so one point does not control the tail; Nicolas (1983) picks x along a Landau-type
oscillation sequence. (b) is the real wall. Its inputs are now mostly in the kernel (sections 3 and 4).

**One theorem bundling every route.** [`RMA_rh_master`](rh-reductions/RM54a_rh_master.CLEAN.lean) proves that any one
of these implies Mathlib's `RiemannHypothesis`: a one-sided ψ upper bound, a ψ lower bound, a θ bound,
(Nicolas at every x ≥ 3 ∧ transfer), or (Robin ∧ part 2). It also proves that ¬RH forces ψ(x) − x to exceed C·x^(1/2+ε)
on **both** sides for every C, and Ingham's Ω± below 1/2.

## 2. RH reductions (`rh-reductions/`, all std axioms)

| file | theorem | what it says |
|---|---|---|
| RM37 | `RM37_sigma_lcm`, `RM37_ratio` | σ(lcm(1..N)) as a product over primes; σ(p^a)/p^a ≥ (p/(p−1))(1 − 1/N) |
| RM38 | `RM38_sigma_ratio_lcm` | σ(n)/n ≥ (1 − π(N)/N) · ∏_{p≤N} p/(p−1) at n = lcm(1..N) |
| RM39 | `RM39_theta_big`, `RM39_L_lower`, `RM39_Lpsi_upper`, `RM39_core` | x ≥ e^100 ⇒ θ(x) ≥ 0.23x, log θ ≥ log x − 3.4, log ψ ≤ log x + 4.4 |
| RM40 | `RM40_part3_large_c` | **Robin converse, part 3, for every c ≥ 20**: Osc(c) forces σ(n) ≥ e^γ n log log n at some n ≥ 5041 |
| RM41 | `RM41_rh_from_robin_no_part3` | RH ⇐ Robin + (¬RH ⇒ ∃c ≥ 20, Osc c). **Valid, but see the correction in §5** |
| **RM43** | `RM43_rh_from_nicolas_split` | **RH ⇐ (∀x ≥ 3, NicolasHolds x) + (¬RH ⇒ ∃x ≥ 3, ¬NicolasHolds x)** |
| RM53c | `RM53c_transfer_of_link`, `RM53c_transfer_of_deficitLink`, `RM53c_deficitLink_of_link` | valid theorems on a **wrong-sign** hypothesis (§5): kept as a record, a dead end |
| **RM54a** | `RMA_rh_master` | every route in one theorem, plus two-sided ¬RH oscillation |
| **RM55c** | `RM55c_notRH_theta_excess`, `RM55c_transfer_of_excessLink`, `RM55c_excessLink_of_mertensSign` | **¬RH ⇒ θ excess; transfer ⇐ ExcessLink ⇐ MertensExcessSign** |

## 3. Mertens' three theorems, with the exact main term (`mertens/`, all std axioms)

| file | statement |
|---|---|
| RM17, RM17c, RM18b | Abel summation bridge; Σ_{2<p≤b} (log p)/p between log 2·log(b/2) − 60 and (log 4 + 4)(1 + log(b/2)) |
| RM19, RM19b | Σ_{2<p≤b} 1/p ≍ log log b, both sides |
| RM20, RM21 | Mertens 3 in log and in product form, both sides |
| RM22, RM23 | Σ 1/p and ∏ p/(p−1) are unbounded (quantitative Euler) |
| RM24, RM25 | Legendre: Σ_{n≤N} log n = Σ_{d≤N} Λ(d)⌊N/d⌋; N log N − N ≤ log N! ≤ N log N |
| **RM26** | **Mertens 1, exact coefficient**: log N − 1 ≤ Σ_{d≤N} Λ(d)/d ≤ log N + log 4 + 4 |
| RM28, **RM29** | Σ_{k≤t} Λ(k)/k = log t + O(1); **Mertens 2 for Λ, coefficient 1**, explicit both sides |
| RM30 | the prime-power tail Σ (Λ(n) − [n prime] log n)/n ≤ 40 |
| RM31, RM32, **RM33** | **Mertens 1 and 2 for primes**, coefficient 1: Σ_{p≤b} 1/p = log log b + O(1), explicit |
| **RM34, RM35** | **Mertens 3**: Σ log(p/(p−1)) = log log b + O(1); c₁·log b ≤ ∏_{2<p≤b} p/(p−1) ≤ c₂·log b |
| RM46 | the Mertens-2 remainder is Cauchy, at rate (log 4 + log 2 + 5)/log a |
| **RM47** | **the Mertens-2 constant M exists** |
| RM54a | `RMA_mertens_two_constant`: M with explicit rate C/log(m+2) and an explicit interval containing it |

## 4. The γ link: 4 of 5 pieces for "the Mertens constant is γ" (`gamma-link/`, all std axioms)

| piece | file | Lean statement (abridged) |
|---|---|---|
| analytic γ | RM44 | `exp(Σ_p −log(1 − p^−s)) − 1/(s−1) → γ` as s → 1, Re s > 1 |
| residue | RM45 | `(s−1)·exp(Σ_p −log(1 − p^−s)) → 1` |
| C1 | RM48 | `−log(1 − p^−s) = Σ_{k≥1} Λ(p^k)/log(p^k)·(p^k)^−s`, every prime, s > 0 |
| C2 | RM49 | `Σ_n Λ(n)/log n·n^−s = Σ_p −log(1 − p^−s)`, real s > 1 |
| C3 block | RM51h | partial sums O(t^r), r < s ⇒ `A(t)·t^(−s−1)` integrable on [1, ∞) |
| C4 | RM50 | `∫₀^∞ log t · e^−t dt = −γ` |
| C5 input | RM52h ×2 | `σ·ζ(1+σ) → 1` and `log ζ(1+σ) + log σ → 0` as σ → 0⁺ |
| **C3 assembly + C5** | — | **OPEN.** Plug A(t) = log log t + M + o(1) into Mathlib's `LSeries_eq_mul_integral_of_nonneg` (SumCoeff.lean:159), ε/T split, compare ⇒ M = γ − 1/2 (RM47's sums start at n = 3) |

## 5. Two corrections, found by this night's own controls

**RM41's part 2 is at the wrong scale.** `Osc c` asks for f − 1 ≥ c/log x, where f is the Nicolas ratio. ¬RH only
gives log f = Ω(x^(−b)) with b < 1/2 (Nicolas 1983), and at x = 10¹⁰ that is 10⁻⁴ against 0.043·c. A positive control
planted off-line zeros at Re 0.5, 0.6 and 0.7: none reached Osc(20) (max (f−1)·log x was 1.30 to 2.14). The same
plants make the Nicolas criterion fail at about 9,400 primes each, so RM43 replaces RM41 as the route.

**RM53c's DeficitLink has the wrong sign.** log f = (Mertens-3 remainder) + (x − θ)/(x log x), and both terms grow
with a θ deficit, so a deficit makes Nicolas *hold*. Data on primes 10³ to 10⁶: corr(log f, deficit) = +0.136.
RM55c rebuilds the reduction on a θ **excess**, which is the direction Nicolas fails in.

## 6. Whole-problem shots (`whole-shots/`, honest NOT YET)

RM27 (RiemannHypothesis outright), RM36a/b/c (Robin, part 2, part 3 as whole statements), RM42 (part 2),
RM54a_rh_whole_shot (RH through the master's Nicolas route). The kernel refused each one; every log carries `sorryAx`.

## 7. Unfired at shutdown (`unfired/`)

`RM56c_euler_side.lean`, `RM57a_prime_recip_abel.lean` (the exact Abel identity for Σ 1/p with θ weights) and
`RM57a_rh_nicolas_mertens_master.lean` (RH ⇐ Nicolas-all + MertensExcessSign) were written, then the pool box went
down. No verdict. They are the first shots to fire on the next pool.

## 8. Data (`data/`, measurement, not proof)

`nic.py N` (the Nicolas ratio at every prime ≤ N), `mconst.py N` (the Mertens constant), `rh_state.py` (CLEAN census
of every RM shot), `kbk10.py`/`kbk10.out` (every RH criterion on real numbers to 10⁷, with controls).

- Nicolas f > 1 at every prime ≤ 3·10⁶ (216,815 primes) and ≤ 10⁷ (minimum f = 1.0000395).
- (f − 1)·√x·log x falls from 2.28 (10³) to 2.02 (10⁷); on [10⁶, 10⁷] it stays in [1.991, 2.055], close to
  Nicolas' RH constant 2 + β = 2.0462.
- Negative control: shifting γ by 10⁻³ makes f ≤ 1 at 74,272 primes ≤ 10⁶, so the instrument is sensitive.
- Mertens constant: Σ_{n≤N} Λ(n)/(n log n) − log log N = 0.577264 (10⁵), 0.577187 (10⁶) against γ = 0.577216.
- A two-term Abel model explains R² = 0.880 of the Mertens-3 remainder (null 0.0003).

## Honest notes

- The fabric copies of every file, attempts included, are in `evidence/rh-core-full/rh-core/fabric/`. A file counts as
  proved only when its own `.fire.log` prints the std-axiom line.
- Formalization novelty is a search result, not a proof of absence: as far as two web searches and a Mathlib grep
  found on 10-28, no Lean formalization of the Robin or Nicolas criteria exists elsewhere.
- PrimeNumberTheoremAnd (Kontorovich–Tao) with Math Inc's Gauss agent has the strong Prime Number Theorem in Lean,
  which is far stronger than the Mertens asymptotics here.
