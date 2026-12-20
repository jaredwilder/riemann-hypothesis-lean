import Mathlib

theorem mg_L02_sq_plus_one_8a81de8b9d  : ∀ x : ℝ, 0 < x ^ 2 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
