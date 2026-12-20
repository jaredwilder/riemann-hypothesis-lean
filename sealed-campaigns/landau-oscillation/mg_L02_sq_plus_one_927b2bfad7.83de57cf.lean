import Mathlib

theorem mg_L02_sq_plus_one_927b2bfad7  : ∀ x : ℝ, 0 < x ^ 4 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
