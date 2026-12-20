import Mathlib

theorem mg_weil_gauss_square_pos_47e6562d3e (x : ℝ) : 0 < Real.exp (-x ^ 4) * Real.exp (-x ^ 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
