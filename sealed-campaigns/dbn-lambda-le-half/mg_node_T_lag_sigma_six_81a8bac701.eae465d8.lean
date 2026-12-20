import Mathlib

theorem mg_node_T_lag_sigma_six_81a8bac701  : ∑ d ∈ Nat.divisors 6, d = 12 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
