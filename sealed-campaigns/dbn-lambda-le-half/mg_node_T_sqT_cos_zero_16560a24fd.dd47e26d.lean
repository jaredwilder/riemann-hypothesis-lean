import Mathlib

theorem mg_node_T_sqT_cos_zero_16560a24fd (z : ℂ) : Complex.cos (z * ((0:ℝ):ℂ)) = 1 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
