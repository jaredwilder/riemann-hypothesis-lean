import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  exact SeqAttack_landau_oscillation_T_w0L10_psi_pow_le_linear_0 C θ hθ hC

#print axioms check_me
