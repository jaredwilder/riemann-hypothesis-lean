import Mathlib

theorem mg_weil_positivity_square_c945bc795b  : ∀ x : ℝ, 0 ≤ x ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
