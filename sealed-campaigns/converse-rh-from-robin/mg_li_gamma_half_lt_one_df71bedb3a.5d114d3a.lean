import Mathlib

theorem mg_li_gamma_half_lt_one_df71bedb3a (hγ2 : Real.eulerMascheroniConstant < 2) : Real.eulerMascheroniConstant / 2 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
