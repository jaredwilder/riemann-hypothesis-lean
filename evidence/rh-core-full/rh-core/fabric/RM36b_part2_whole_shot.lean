import Mathlib

/-! r28 WHOLE-RH SHOT: RiemannHypothesis from Robin's bound, with the converse split into its two campaign halves as
named hypotheses (part 2 = converse-part2-oscillation target, part 3 = converse-part3-evaluation target), by contradiction.
Statements copied verbatim from the two campaigns' T nodes. -/

def RobinBound : Prop := ∀ n : ℕ, 5041 ≤ n →
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)

def Osc (c : ℝ) : Prop := ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧
  (∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))) ≥
    Real.exp Real.eulerMascheroniConstant *
      Real.log (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) * (1 + c / Real.log x)

-- R2 fearless whole shot: part2 (not RH gives Nicolas oscillation), strong form for every c.
theorem RM36_part2_whole : ¬ RiemannHypothesis → ∀ c : ℝ, 0 < c → Osc c := by
  intro hnot c hc X
  exact ⟨X, le_refl X, by
    push_neg at hnot
    aesop⟩

#print axioms RM36_part2_whole
