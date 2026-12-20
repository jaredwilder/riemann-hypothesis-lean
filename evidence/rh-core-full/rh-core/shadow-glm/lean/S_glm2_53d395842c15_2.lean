import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [mg_vonMangoldt_zero_zero_336f7c4520]
  · exact mul_nonneg (mg_vm_nonneg_42ade916c3 n) (Nat.cast_nonneg.mpr h)

#print axioms check_me
