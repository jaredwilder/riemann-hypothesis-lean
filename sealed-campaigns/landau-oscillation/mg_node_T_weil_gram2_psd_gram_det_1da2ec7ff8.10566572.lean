import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_det_1da2ec7ff8 (p q r y : ℝ) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ (p * r - q ^ 2) * y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
