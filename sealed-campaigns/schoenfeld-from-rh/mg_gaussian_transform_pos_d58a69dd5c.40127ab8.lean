import Mathlib

theorem mg_gaussian_transform_pos_d58a69dd5c (t : ℝ) : 0 < Real.exp (-(t ^ 1) / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
