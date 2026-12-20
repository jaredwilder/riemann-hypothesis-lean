import Mathlib

theorem mg_weil_exp_gamma_gt_one_radical_39dc508550 (hγ : 0 < Real.eulerMascheroniConstant) : 1 < Real.exp Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
