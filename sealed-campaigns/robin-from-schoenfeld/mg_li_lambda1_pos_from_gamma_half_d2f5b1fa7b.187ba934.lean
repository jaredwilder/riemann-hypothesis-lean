import Mathlib

theorem mg_li_lambda1_pos_from_gamma_half_d2f5b1fa7b (hγ : 1 / 2 ≤ Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 5 / 2) : 0 < 1 + Real.eulerMascheroniConstant / 1 - Real.log (4 * Real.pi) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
