import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  exact SeqAttack_landau_oscillation_T_w0L16_vm_times_n_nonneg_0 n

#print axioms check_me
