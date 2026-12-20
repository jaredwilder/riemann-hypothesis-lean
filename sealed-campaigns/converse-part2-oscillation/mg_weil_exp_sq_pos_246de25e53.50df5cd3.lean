import Mathlib

theorem mg_weil_exp_sq_pos_246de25e53 (x : ℝ) : 0 < Real.exp x ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
