import Mathlib

theorem mg_node_T_box_cutoff_monotone_0def930c2a (T T' : ℝ) (h : T ≤ T') (s : ℂ) (hs : |s.im| ≤ T) : |s.im| ≤ T' := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
