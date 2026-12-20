import Mathlib

theorem mg_l_lam1_pos_from_bound_9614199e21  : ∀ g l : ℝ, 0 < 2 + g - l → 0 < 1 + g / 2 - l / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
