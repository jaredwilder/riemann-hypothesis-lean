import Mathlib

theorem mg_l_lam1_pos_from_bound_a0f2a21f74  : ∀ g l : ℝ, 0 < 1 + g - l → 0 < 1 + g / 2 - l / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
