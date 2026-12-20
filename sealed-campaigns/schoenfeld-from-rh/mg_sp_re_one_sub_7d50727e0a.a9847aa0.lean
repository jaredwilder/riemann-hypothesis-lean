import Mathlib

theorem mg_sp_re_one_sub_7d50727e0a (s : ℂ) : (1 - s).re = 1 - s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
