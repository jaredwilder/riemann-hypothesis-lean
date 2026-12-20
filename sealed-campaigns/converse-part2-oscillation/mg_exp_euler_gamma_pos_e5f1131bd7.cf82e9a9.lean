import Mathlib

theorem mg_exp_euler_gamma_pos_e5f1131bd7  : 0 < Real.exp Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
