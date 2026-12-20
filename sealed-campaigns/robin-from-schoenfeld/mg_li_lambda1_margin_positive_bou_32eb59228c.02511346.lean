import Mathlib

theorem mg_li_lambda1_margin_positive_bou_32eb59228c (hγ : 341 / 625 < Real.eulerMascheroniConstant) (hL : Real.log (4 * Real.pi) < 1591 / 625) : 0 < 4 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
