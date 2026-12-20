import Mathlib

theorem mg_w_two_term_21a967a010  : ∀ a b : ℝ, 0 ≤ 4 * a ^ 2 - 2 * a * b + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
