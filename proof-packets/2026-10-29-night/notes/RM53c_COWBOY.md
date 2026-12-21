# RM53c KERNEL COWBOY - transfer : ¬RH → ∃ x ≥ 3, ¬NicolasHolds x

## Round 1 - RM53c_link_transfer.lean - CLEAN (rc 0), axioms [propext, Classical.choice, Quot.sound]
RM53c_transfer_of_link : NicolasLink → transfer, where
NicolasLink := ∃ K, ∀ x ≥ 3, P(x) ≤ e^γ·log S(x)·exp((K√x − (x − θ x))/x)
(P = ∏_{p≤x} p/(p−1), S = Σ_{p≤x} log p). Uses RM15b dips with C = max K 0 + 3 (forces x ≥ 3).
Remaining failing obligation (R1): NicolasLink itself (an Abel/Stieltjes one-sided bound).

## Rounds 2-4 - RM53c_deficit_transfer.lean - CLEAN (rc 0), both theorems axioms [propext, Classical.choice, Quot.sound]
RM53c_transfer_of_deficitLink : DeficitLink → transfer
RM53c_deficitLink_of_link     : NicolasLink → DeficitLink   (so DeficitLink is strictly the weaker ask)
DeficitLink := ∃ c > 0, ∀ ε > 0, ∃ K, ∀ x ≥ 3, K·x^(1/2+ε) < c·(x − θ x) → ¬NicolasHolds x
(only needs Nicolas to fail at points of large θ-deficit; any power-saving error x^(1/2+ε), any c).

## EXACT REMAINING FAILING OBLIGATION (start here)
Prove DeficitLink. Classical route: Mertens 3 with exact γ in Abel form
  log P(x) = γ + log log x + ∫_x^∞ (θ(t) − t)(1 + log t)/(t² log² t) dt + O(1/x)-type tail
plus log log θ(x) = log log x + log(1 − (x−θ)/x)/log x + ..., then show the deficit term
c(x−θ)/(x log x) dominates the integral tail when x−θ ≫ x^(1/2+ε). Hard part: the integral tail
∫_x^∞ (θ−t)... is NOT controlled by the single deficit at x under ¬RH (θ−t oscillates); Nicolas
handles it by choosing x along a sequence where the tail is also favorable (Ω± oscillation
theorem, Landau). So the true smallest obligation is DeficitLink ALONG SOME SEQUENCE: weaken
the hypothesis to "∃ unboundedly many x with deficit > K x^(1/2+ε) AND ¬Nicolas" - which is
Nicolas' theorem itself; no further pure-logic shrink is available from RM15b alone.
Not attempted / not CLEAN: the Abel identity, exact-γ Mertens 3 (RM51h/RM52h absent at run time).
## CORRECTION (coordinator): DeficitLink has the WRONG SIGN - a theta deficit makes Nicolas HOLD
(loglog x - loglog theta > 0). RM53c files stay CLEAN but are a dead end. Nicolas FAILS at theta EXCESS.

## RM55c round 1 - RM55c_excess_transfer.lean - CLEAN (rc 0)
RM55c_notRH_theta_excess : ¬RH → ∃ ε>0, ∀ C, ∃ x ≥ 2, C x^(1/2+ε) < θ x − x
  (RM15_notRH_oscillation psi-excess, run with C + 4/ε, then Chebyshev.psi_sub_theta_le and
   log x ≤ x^(ε/2)/(ε/2); no large-x cutoff needed)  axioms [propext, Classical.choice, Quot.sound]
RM55c_transfer_of_excessLink : ExcessLink → transfer          axioms [propext, Classical.choice, Quot.sound]
ExcessLink := ∃ c>0, ∀ ε>0, ∃ K, ∀ x ≥ 3, K x^(1/2+ε) < c(θ x − x) → ¬NicolasHolds x

## RM55c round 2 - RM55c_mertens_excess.lean - CLEAN (rc 0), axioms [propext, Classical.choice, Quot.sound]
RM55c_excessLink_of_mertensSign : MertensExcessSign → ExcessLink   (so transfer ⇐ MertensExcessSign)
MertensExcessSign := ∃ c>0, ∀ ε>0, ∃ K, ∀ x ≥ 3, K x^(1/2+ε) < c(θ x − x) →
    log ∏_{p≤x} p/(p−1) ≤ γ + log log x
(theta has dropped out of the log: when theta exceeds x, log log θ > log log x, so the
Mertens-3 error A(x) = log P − γ − loglog x being ≤ 0 is enough.)
CAVEAT: this hypothesis implies ExcessLink. It is NOT shown equivalent and NOT shown smaller; it
throws away the slack loglog θ − loglog x ≈ (θ−x)/(x log x).

## EXACT REMAINING FAILING OBLIGATION
Prove MertensExcessSign (or ExcessLink directly). It needs:
 (a) exact-γ Mertens 3 in Abel form: A(x) = −∫_x^∞ (θ(t)−t)(1+log t)/(t² log² t) dt + O(1/(√x log x))-type
     explicit error (the RM51h/RM52h/RM50/RM54a footing feeds the γ constant; the Abel/Stieltjes
     identity with explicit tail is still missing in Lean);
 (b) control of that tail integral at the chosen excess point. Under ¬RH, θ−t oscillates, so the
     tail cannot be bounded from the value at the single point x. Nicolas picks x along a Landau
     oscillation sequence. This is the real wall.
