import Mathlib

theorem mg_gaussian_transform_pos_377b386994 (t : ℝ) : 0 < Real.exp (-(t ^ 1) / 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
