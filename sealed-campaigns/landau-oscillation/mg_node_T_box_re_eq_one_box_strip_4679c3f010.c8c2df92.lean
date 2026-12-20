import Mathlib

theorem mg_node_T_box_re_eq_one_box_strip_4679c3f010 (s : ℂ) (h : s.re = 1) : s.re ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
