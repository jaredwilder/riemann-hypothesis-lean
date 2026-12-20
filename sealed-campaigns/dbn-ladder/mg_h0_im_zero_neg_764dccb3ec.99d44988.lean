import Mathlib

theorem mg_h0_im_zero_neg_764dccb3ec  : ∀ z : ℂ, z.im = 0 → (-z).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
