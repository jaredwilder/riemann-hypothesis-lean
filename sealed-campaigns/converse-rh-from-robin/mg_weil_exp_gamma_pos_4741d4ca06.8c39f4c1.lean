import Mathlib

theorem mg_weil_exp_gamma_pos_4741d4ca06  : (0:ℝ) < Real.exp Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
