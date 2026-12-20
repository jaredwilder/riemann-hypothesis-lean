import Mathlib

theorem mg_weil_gauss_square_pos_1a03b8be83 (x : ℝ) : 0 < Real.exp (-x ^ 1) * Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
