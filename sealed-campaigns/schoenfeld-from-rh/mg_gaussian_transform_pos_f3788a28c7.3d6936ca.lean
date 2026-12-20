import Mathlib

theorem mg_gaussian_transform_pos_f3788a28c7 (t : ℝ) : 0 < Real.exp (-(t ^ 2) / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
