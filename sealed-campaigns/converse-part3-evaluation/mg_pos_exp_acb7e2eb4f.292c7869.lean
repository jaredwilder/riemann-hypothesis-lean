import Mathlib

theorem mg_pos_exp_acb7e2eb4f (x : ℝ) : 0 < Real.exp x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
