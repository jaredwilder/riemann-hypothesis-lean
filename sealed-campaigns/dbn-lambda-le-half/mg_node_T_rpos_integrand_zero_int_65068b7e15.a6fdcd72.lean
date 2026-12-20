import Mathlib

theorem mg_node_T_rpos_integrand_zero_int_65068b7e15 (z : ℂ) : (∫ u in Set.Ioi (0:ℝ), (0:ℂ) * Complex.cos (z * u)) = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
