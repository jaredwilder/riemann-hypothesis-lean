import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  intro x hx
  have h1 : (1 : ℝ) ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 2) hx
  have hθ' : θ ≤ (1 : ℝ) := by omega
  have h := mg_rpow_mono_exp_1a21c9f0bc x θ 1 h1 hθ'
  exact mul_le_mul_of_nonneg_left h hC

#print axioms check_me
