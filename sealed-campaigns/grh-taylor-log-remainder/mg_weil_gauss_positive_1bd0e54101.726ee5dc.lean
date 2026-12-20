import Mathlib

theorem mg_weil_gauss_positive_1bd0e54101 (t : ℝ) : 0 ≤ Real.exp (-t ^ 4) * Real.exp (-(-t) ^ 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
