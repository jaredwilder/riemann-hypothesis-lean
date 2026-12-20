import Mathlib

theorem mg_li_zero_re_two_term_e02245c6d4 (s : ℂ) (hz : riemannZeta s = 0) (hline : s.re = 1/2) : 0 ≤ (1/s - 1/s^1).re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
