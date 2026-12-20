import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_ide_0a62000a1c (p q r x y : ℝ) : p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) = (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
