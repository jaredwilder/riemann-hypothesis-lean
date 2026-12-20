import Mathlib

theorem mg_li_gamma_pos_of_half_147f5ae6e8 (hγ : (1/2:ℝ) < Real.eulerMascheroniConstant) : 0 < Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
