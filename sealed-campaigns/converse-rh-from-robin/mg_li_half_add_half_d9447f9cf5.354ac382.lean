import Mathlib

theorem mg_li_half_add_half_d9447f9cf5  : ∀ a : ℝ, a / 2 + a / 2 = a := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
