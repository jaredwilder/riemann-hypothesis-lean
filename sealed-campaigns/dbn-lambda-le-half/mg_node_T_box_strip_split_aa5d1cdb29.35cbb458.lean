import Mathlib

theorem mg_node_T_box_strip_split_aa5d1cdb29 (s : ℂ) : s.re < 1 ∨ 1 ≤ s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
