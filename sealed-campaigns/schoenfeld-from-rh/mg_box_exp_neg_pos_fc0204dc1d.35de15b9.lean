import Mathlib

theorem mg_box_exp_neg_pos_fc0204dc1d (T : ℝ) : 0 < Real.exp (-T) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
