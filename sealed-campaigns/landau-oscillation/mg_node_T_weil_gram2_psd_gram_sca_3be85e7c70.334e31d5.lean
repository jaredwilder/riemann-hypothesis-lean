import Mathlib

theorem mg_node_T_weil_gram2_psd_gram_sca_3be85e7c70 (p q r x y c : ℝ) : p * (c * x) ^ 2 + 2 * q * (c * x) * (c * y) + r * (c * y) ^ 2 = c ^ 2 * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
