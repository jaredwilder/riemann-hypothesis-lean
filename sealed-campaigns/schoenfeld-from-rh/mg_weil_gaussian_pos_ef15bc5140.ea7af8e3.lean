import Mathlib

theorem mg_weil_gaussian_pos_ef15bc5140 (t : ℝ) : 0 < Real.exp (-(t^1)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
