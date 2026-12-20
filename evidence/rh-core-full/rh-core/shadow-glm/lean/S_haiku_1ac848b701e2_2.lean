import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  exact ⟨(((a + 1) / 2 : ℝ) : ℂ), by simp only [Complex.ofReal_re]; constructor <;> linarith⟩

#print axioms check_me
