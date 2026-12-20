import Mathlib

theorem mg_weil_archimedean_gaussian_nonn_e63f14f265 (a : ℝ) (ha : 0 < a) (t : ℝ) : 0 ≤ Real.exp (-a * t^4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
