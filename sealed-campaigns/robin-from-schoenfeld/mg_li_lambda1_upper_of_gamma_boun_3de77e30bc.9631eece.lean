import Mathlib

theorem mg_li_lambda1_upper_of_gamma_boun_3de77e30bc (hγ : Real.eulerMascheroniConstant < 2 / 3) (hL : 2 < Real.log (4 * Real.pi)) : 1 + Real.eulerMascheroniConstant / 4 - Real.log (4 * Real.pi) / 2 < 1 / 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
