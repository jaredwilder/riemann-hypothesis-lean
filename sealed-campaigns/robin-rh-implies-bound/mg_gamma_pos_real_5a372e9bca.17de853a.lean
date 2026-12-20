import Mathlib

theorem mg_gamma_pos_real_5a372e9bca (s : ℝ) (hs : 0 < s) : 0 < Real.Gamma s := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
