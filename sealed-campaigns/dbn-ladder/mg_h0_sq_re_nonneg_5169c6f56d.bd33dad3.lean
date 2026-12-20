import Mathlib

theorem mg_h0_sq_re_nonneg_5169c6f56d  : ∀ z : ℂ, 0 ≤ z.re ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
