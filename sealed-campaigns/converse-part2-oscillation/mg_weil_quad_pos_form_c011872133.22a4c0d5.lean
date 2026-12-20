import Mathlib

theorem mg_weil_quad_pos_form_c011872133 (x y : ℝ) : 0 ≤ 4 * x ^ 2 + 2 * x * y + y ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
