import Mathlib

theorem mg_weil_gauss_positive_9a9d1c2fad (t : ℝ) : 0 ≤ Real.exp (-t ^ 2) * Real.exp (-(-t) ^ 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
