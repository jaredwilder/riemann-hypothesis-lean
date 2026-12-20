import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  intro x hx
  have h1 : x ^ θ ≤ x ^ (1 : ℝ) :=
    mg_rpow_mono_exp_1a21c9f0bc x θ (1 : ℝ) hx (le_of_lt hθ)
  exact mg_hyp_mono_C_28d8076f18 C C _ le_rfl
    (mg_rpow_pos_base_e3d23839fb x θ (by linarith))

#print axioms check_me
