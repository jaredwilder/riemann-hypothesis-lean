import Mathlib

theorem mg_weil_archimedean_gauss_pos_87c167b24b (σ : ℝ) (hσ : 0 < σ) : 0 < Real.sqrt (4 * Real.pi) * Real.exp (-(σ : ℝ) ^ 1 / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
