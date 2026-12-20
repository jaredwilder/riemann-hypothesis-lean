import Mathlib

theorem mg_li_lambda1_double_c45d56ba4d (γ L : ℝ) : 2 * (1 + γ / 2 - L / 2) = 2 + γ - L := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
