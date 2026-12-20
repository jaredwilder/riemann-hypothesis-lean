import Mathlib

theorem mg_weil_gauss_square_pos_c0c04f6c6f (x : ℝ) : 0 < Real.exp (-x ^ 4) * Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
