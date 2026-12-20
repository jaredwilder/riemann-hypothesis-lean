import Mathlib

theorem mg_node_T_rpos_complex_cos_zero_15b3f0efd5  : Complex.cos (0:ℂ) = 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
