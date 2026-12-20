import Mathlib

theorem mg_weil_gauss_square_pos_ed9e248b4b (x : ℝ) : 0 < Real.exp (-x ^ 2) * Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
