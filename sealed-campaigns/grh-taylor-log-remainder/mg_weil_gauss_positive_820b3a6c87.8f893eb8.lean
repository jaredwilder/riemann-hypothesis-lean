import Mathlib

theorem mg_weil_gauss_positive_820b3a6c87 (t : ℝ) : 0 ≤ Real.exp (-t ^ 1) * Real.exp (-(-t) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
