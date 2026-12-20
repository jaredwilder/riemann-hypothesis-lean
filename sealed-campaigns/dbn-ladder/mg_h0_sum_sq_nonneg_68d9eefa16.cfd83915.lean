import Mathlib

theorem mg_h0_sum_sq_nonneg_68d9eefa16  : ∀ z : ℂ, 0 ≤ z.im ^ 2 + z.re ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
