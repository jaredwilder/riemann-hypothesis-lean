import Mathlib

theorem mg_weil_gauss_positive_796d9b8ffa (t : ℝ) : 0 ≤ Real.exp (-t ^ 4) * Real.exp (-(-t) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
