import Mathlib

theorem mg_h0_sum_sq_nonneg_728b3ca515  : ∀ z : ℂ, 0 ≤ z.im ^ 4 + z.re ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
