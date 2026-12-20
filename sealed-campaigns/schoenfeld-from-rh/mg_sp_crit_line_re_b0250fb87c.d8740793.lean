import Mathlib

theorem mg_sp_crit_line_re_b0250fb87c (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
