import Mathlib

theorem mg_h0_sum_sq_nonneg_9d668594fd  : ∀ z : ℂ, 0 ≤ z.im ^ 4 + z.re ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
