# The zero-free region already hiding in the RH archive

**Research owner:** Jared Wilder  
**RH excavation:** RH-L06, 2026-10-27 UTC  
**Release status:** PRIVATE / internal mathematics. **No public release authorized.**

## The strongest new consequence of the supplied drop

The October source archive already contains two unconditional, separate theorem statements:

1. **Unbounded high-height theorem**, `ZetaZeroFreeRegion_DVP.CLEAN.lean:1502`, `zeta_zero_free_region`. For some `c_h > 0`, for every real `t` with `|t| >= 2` and real `sigma > 1 - c_h/log|t|`, `riemannZeta (sigma + i*t) != 0`. The session transcript records an exact `CLEAN` verdict and its standard-axiom report in `rendered/subagents/agent-aca8959daa01e4e3a.md`, following the `zf/DVP.lean` checker call. The previously committed proof packet preserves that provenance.
2. **Every finite height**, `CoreAway.CLEAN.lean:5` (also `RHQuarterBand.CLEAN.lean`), `zeta_zero_free_band`. For every real `T`, there is `delta > 0` such that all complex `s` with `|Im s| <= T` and `Re s >= 1 - delta` satisfy `riemannZeta s != 0`. Transcript `rendered/subagents/agent-ad60513d07c479f60.md` displays the theorem's standard-axiom report; `agent-aca8959daa01e4e3a.md` independently lists its CLEAN proof.

### Exact analytic deduction, including the non-strict boundary

Choose the high-height witness `c_h > 0`, and obtain `delta > 0` from the finite-band theorem with `T=2`.
Set

```
c := (min c_h (delta * log 2)) / 2.
```

Then `c > 0`. Put `L := log (|t| + 2)`, so `L >= log 2 > 0`. Suppose

```
1 - c/L <= sigma.
```

- If `|t| <= 2`, then `c/L <= delta/2 < delta`; hence `sigma > 1 - delta`, and the finite-height band applies.
- If `|t| >= 2`, then `log|t| > 0`, `L > log|t|`, and `c/L < c_h/log|t|`; hence `sigma > 1 - c_h/log|t|`, and the unbounded high-height theorem applies.

This proves, *mathematically from the two archived theorem statements*, the all-height theorem:

> There exists `c > 0` such that **for every real `t` and `sigma`**, if `sigma >= 1 - c/log(|t|+2)` then `zeta(sigma+i*t)` is nonzero.

Importantly, the half-sized constant makes this a **closed (`>=`) inequality**, not merely the open-boundary version. The proof never needs to compute the numerical value of `c`. The underlying theorem is classical (de la Vallée Poussin), **not a novel analytic theorem**.

### Formalization gate

**Status `MATHEMATICALLY DERIVED, LEAN ASSEMBLY PENDING`.** Each ingredient has a recorded Lean-kernel result from the archived run, but the *composed statement above* has **not** been submitted to Lean in this pass. No compiler is available in the current research container. A clean verification must compile a file containing both imported results and the elementary real-log inequality proof, then print axioms of the final theorem. No claim of a new CLEAN proof until that receipt exists.

### Exact comparator

- Prove2Me, `SEF.zero_free_region_classical`, dated October 22, 2026: <https://prove2.me/theorems/7bded468-8dd7-4810-a39a-4df347930f6d>. Its displayed formal target is the same all-height, non-strict `log(|t|+2)` form; the published page currently displays `sorry` as the proof. **A visible open target is an opportunity, not proof that nobody has already formalized a mathematically equivalent theorem.**
- Prove2Me, `Davenport.zeta_zero_free_region_large_height`, dated September 3, 2026: <https://prove2.me/theorems/8b4403df-a14e-498e-b159-82438056499f>, marked Proved for a related high-height form. No first-formalization claim for the general zero-free region.
- Bellotti, Trudgian and Yang, *Zero-free regions inspired by work of Heath-Brown* (2026), <https://arxiv.org/abs/2603.21490>, prove an **explicit** `1/(4.896 log t)` classical region for `t >= 3`. Jared's `c` is existential; the current proof does not beat this numerical bound.

## More recoveries from the precise source and checker transcripts

**Uniform lower bound on a whole vertical line.** `ZetaGrowth.CLEAN.lean:452` proves with standard-axiom checker report:

```
forall gamma : Real,
  2 - pi^2/6 <= norm (riemannZeta (2 + gamma * I)).
```

The explicit numerical floor is about `0.355066`. It holds at **every ordinate**, not just tested heights. Proof uses the absolutely convergent Dirichlet series and the zeta-two identity to bound all terms after `n=1`. Classical inequality; independently formalized route. Transcript: `agent-aca8959daa01e4e3a.md:951-952`.

**Full right-half-plane growth bound.** `ZetaGrowth.CLEAN.lean:437` proves

```
0 < Re s, s != 1  ->
  norm (riemannZeta s) <= 1 + 1/norm(s-1) + norm(s)/Re s.
```

Recorded standard-axiom report in that same transcript. This works **throughout `Re s > 0`**, not just on a fixed line; it is the zeta-control input exploited by the disk estimates in the DVP proof. Distinct quantified theorem; classical analytic estimate.

**A weaker Hardy input than an entire boundary-limit formula.** `HardyMoment.CLEAN.lean:530-565` defines `HardyMomentInput`: integrability of the weighted moments and *arbitrarily high even moments of both signs* for some admissible weight parameter. The source proves `hardy_of_moment_input`: this condition implies infinitely many zeros on the critical line, with a recorded standard-axiom checker report `agent-a7f3daaf1450ff888.md:1219`. The other route `hardy_of_limit` requests the *exact alternating boundary limit at every index*, a stricter sufficient condition. The weaker route is strategically useful: proving **just the alternating moment signs somewhere arbitrarily far out** would suffice, without evaluating the limits. Neither premise has yet been proved in the archive, so this is **not a proof of Hardy's theorem**.

**Compact trapped-zero boxes.** `CoreCompact.CLEAN.lean:122` asserts that, for each finite upper height `T`, all *hypothetical* zeros in the right-hand open quarter strip are confined to a compact rectangle

```
1/2 + eta_T <= Re s < 1 - delta_T,
epsilon_T <= Im s <= T,
```

with all three margins positive. Source present; a dedicated final checker receipt for this exact theorem was not located in this pass. This is a nonconstructive compactness theorem, not proof of nonexistence of off-line zeros.

**Alternative log-derivative route.** `ZetaLogDerivBound.CLEAN.lean` derives the right-of-one `Re(-zeta'/zeta)` pole-plus-constant upper bound by specializing Mathlib's von Mangoldt / L-function residue-class auxiliary machinery. This independently routes around part of the earlier compact analytic estimate, but proves **the same** theorem family as `zetaHyp1_proof`; it is a *method* to preserve, **not an extra mathematical breakthrough to double-count**. Its archived `.out` history includes a manually transcribed receipt; prefer fresh checker reproduction for this specific route.

## Next reproducibility handoff

1. Glue the high-height and finite-height Lean declarations into `zeta_zero_free_region_all_heights`, with **closed** comparison `1 - c/log(|t|+2) <= sigma`.
2. Record `CLEAN`, exact toolchain/Mathlib commits, source hashes, and `#print axioms` for the composite theorem. Keep the two parent receipts intact.
3. Independently search equivalent theorem statements and check Prove2Me's actual accepted solutions before asserting formalization priority.
4. Preserve `HardyMomentInput` as a distinct research target, separate from the completed unconditional zero-free region.

**Nothing here proves RH.** The all-height region approaches `Re(s)=1` as `|t|` increases; RH requires excluding **every** zero to the right of `Re(s)=1/2`. The result is nonetheless a useful, fully specified mathematical consequence of the independently recovered Lean theorem components.
