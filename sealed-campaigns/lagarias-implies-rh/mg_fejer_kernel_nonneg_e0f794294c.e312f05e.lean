import Mathlib

theorem mg_fejer_kernel_nonneg_e0f794294c (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) : 0 ≤ (1/(N:ℝ)) * ‖∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k:ℂ) * (θ:ℂ))‖^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
