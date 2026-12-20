import Mathlib

open Finset

/-- The Nicolas ratio at x: prod_{p<=x} p/(p-1) compared with e^gamma log theta(x). -/
def NicolasHolds (x : ℝ) : Prop :=
  Real.exp Real.eulerMascheroniConstant *
      Real.log (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) <
    ∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))

-- CORRECT-SCALE split (replaces the c/log x split of RM41): RH follows from Nicolas' inequality at every x >= 3
-- together with Nicolas' transfer (not RH -> some x >= 3 where it fails). Both hypotheses sit at the true scale.
theorem RM43_rh_from_nicolas_split
    (hall : ∀ x : ℝ, 3 ≤ x → NicolasHolds x)
    (transfer : ¬ RiemannHypothesis → ∃ x : ℝ, 3 ≤ x ∧ ¬ NicolasHolds x) :
    RiemannHypothesis := by
  by_contra hnot
  obtain ⟨x, hx, hfail⟩ := transfer hnot
  exact hfail (hall x hx)

#print axioms RM43_rh_from_nicolas_split
