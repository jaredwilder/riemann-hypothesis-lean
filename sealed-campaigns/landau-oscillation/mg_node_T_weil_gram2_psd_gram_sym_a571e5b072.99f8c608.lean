import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_sym_a571e5b072 (p q r x y : ℝ) : p * (-x) ^ 2 + 2 * q * (-x) * (-y) + r * (-y) ^ 2 = p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
