import Mathlib

theorem mg_an_exp_gamma_log6_pos_e424475350  : 0 < Real.exp Real.eulerMascheroniConstant * Real.log 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
