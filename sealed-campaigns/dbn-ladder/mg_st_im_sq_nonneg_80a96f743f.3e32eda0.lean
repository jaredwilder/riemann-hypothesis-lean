import Mathlib

theorem mg_st_im_sq_nonneg_80a96f743f  : ∀ z : ℂ, 0 ≤ z.im ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
