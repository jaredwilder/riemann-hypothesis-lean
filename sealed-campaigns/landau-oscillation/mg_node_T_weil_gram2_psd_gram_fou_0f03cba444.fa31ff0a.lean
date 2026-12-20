import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_fou_0f03cba444 (p q r : ℝ) : 4 * (p * r - q ^ 2) = 4 * p * r - 4 * q ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
