import Mathlib

theorem mg_w_two_term_7e26e2f03b  : ∀ a b : ℝ, 0 ≤ 2 * a ^ 2 - 2 * a * b + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
