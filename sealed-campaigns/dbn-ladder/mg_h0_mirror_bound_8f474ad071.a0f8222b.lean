import Mathlib

theorem mg_h0_mirror_bound_8f474ad071  : ∀ z : ℂ, (-z).im ^ 2 ≤ 1 ↔ z.im ^ 2 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
