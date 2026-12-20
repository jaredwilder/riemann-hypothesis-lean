import Mathlib

theorem mg_sp_crit_line_re_7a76b45719 (t : ℝ) : ((1 / 1 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
