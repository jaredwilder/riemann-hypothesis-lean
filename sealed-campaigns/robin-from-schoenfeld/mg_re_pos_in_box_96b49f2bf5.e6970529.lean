import Mathlib

theorem mg_re_pos_in_box_96b49f2bf5 (s : ℂ) (hs : 1 ≤ s.re) : 0 < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
