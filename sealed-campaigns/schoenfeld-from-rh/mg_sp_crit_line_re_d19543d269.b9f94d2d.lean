import Mathlib

theorem mg_sp_crit_line_re_d19543d269 (t : ℝ) : ((1 / 4 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
