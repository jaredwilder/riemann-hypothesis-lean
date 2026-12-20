import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_pos.mpr h).le

#print axioms check_me
