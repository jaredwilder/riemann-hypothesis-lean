import Mathlib

theorem mg_li_one_plus_half_gamma_lt_9c162672a6 (hγ : Real.eulerMascheroniConstant < 2 / 3) : 1 + Real.eulerMascheroniConstant / 4 < 4 / 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
