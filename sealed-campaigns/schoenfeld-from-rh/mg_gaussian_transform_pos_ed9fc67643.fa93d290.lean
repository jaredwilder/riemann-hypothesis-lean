import Mathlib

theorem mg_gaussian_transform_pos_ed9fc67643 (t : ℝ) : 0 < Real.exp (-(t ^ 2) / 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
