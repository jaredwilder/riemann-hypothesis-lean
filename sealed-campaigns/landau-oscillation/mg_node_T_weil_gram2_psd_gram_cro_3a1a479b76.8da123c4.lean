import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_cro_3a1a479b76 (p q r x y : ℝ) (hd : 0 ≤ p * r - q ^ 2) : (2 * q * x * y) ^ 2 ≤ 4 * (p * r) * (x * y) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
