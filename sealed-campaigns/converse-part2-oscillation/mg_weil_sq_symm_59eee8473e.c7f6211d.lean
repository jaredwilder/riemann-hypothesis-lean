import Mathlib

theorem mg_weil_sq_symm_59eee8473e (a b : ℝ) : (a - b) ^ 4 = (b - a) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
