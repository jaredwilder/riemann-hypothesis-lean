import Mathlib

theorem mg_an_harm_le_one_add_log_38798f0e76 (n : ℕ) : ((harmonic n : ℚ) : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  exact harmonic_le_one_add_log n
