import Mathlib

theorem mg_node_T_weil_fourier_gauss_sq_n_c0534e9008  : ∀ t : ℝ, 0 ≤ (∫ x : ℝ, Real.exp (-x ^ 2) * Real.cos (2 * Real.pi * t * x)) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
