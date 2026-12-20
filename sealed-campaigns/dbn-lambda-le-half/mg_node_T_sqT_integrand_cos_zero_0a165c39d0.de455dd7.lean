import Mathlib

theorem mg_node_T_sqT_integrand_cos_zero_0a165c39d0 (g : ℝ → ℂ) : (∫ u in Set.Ioi (0:ℝ), g u * Complex.cos (((0:ℝ):ℂ) * (u:ℂ))) = ∫ u in Set.Ioi (0:ℝ), g u := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
