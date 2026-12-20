import Mathlib

theorem mg_node_T_lag_sigma_one_22e0de15e9  : ∑ d ∈ Nat.divisors 1, d = 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
