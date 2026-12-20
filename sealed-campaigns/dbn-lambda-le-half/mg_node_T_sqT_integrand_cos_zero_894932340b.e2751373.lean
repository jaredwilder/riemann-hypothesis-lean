import Mathlib

theorem mg_node_T_sqT_integrand_cos_zero_894932340b (g : ℝ → ℂ) : (∫ u in Set.Ioi (0:ℝ), g u * Complex.cos (((0:ℝ):ℂ) * (u:ℂ))) = ∫ u in Set.Ioi (0:ℝ), g u := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg g, sq_nonneg (g - 1), sq_nonneg (g + 1)]); done) | ((intros; nlinarith [sq_nonneg g, mul_self_nonneg g]); done) | ((intros; positivity); done))
