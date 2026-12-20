import Mathlib

theorem mg_weil_archimedean_gaussian_nonn_fbda78de24 (a : ℝ) (ha : 0 < a) (t : ℝ) : 0 ≤ Real.exp (-a * t^2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
