import Mathlib

theorem mg_weil_archimedean_gauss_pos_88adc8db2e (σ : ℝ) (hσ : 0 < σ) : 0 < Real.sqrt (1 * Real.pi) * Real.exp (-(σ : ℝ) ^ 4 / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
