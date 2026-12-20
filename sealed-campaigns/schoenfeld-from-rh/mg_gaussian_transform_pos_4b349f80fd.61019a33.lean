import Mathlib

theorem mg_gaussian_transform_pos_4b349f80fd (t : ℝ) : 0 < Real.exp (-(t ^ 4) / 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
