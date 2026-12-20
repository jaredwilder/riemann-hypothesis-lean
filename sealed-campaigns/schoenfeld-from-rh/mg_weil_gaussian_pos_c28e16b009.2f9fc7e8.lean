import Mathlib

theorem mg_weil_gaussian_pos_c28e16b009 (t : ℝ) : 0 < Real.exp (-(t^2)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
