import Mathlib

theorem mg_quad_form_pos_0d802b4b84 (a b : ℝ) : 0 ≤ a ^ 2 - 1 * a * b + 2 * b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
