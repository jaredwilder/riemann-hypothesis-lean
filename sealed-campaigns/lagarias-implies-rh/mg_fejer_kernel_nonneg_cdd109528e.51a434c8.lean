import Mathlib

theorem mg_fejer_kernel_nonneg_cdd109528e (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) : 0 ≤ (1/(N:ℝ)) * ‖∑ k ∈ Finset.range N, Complex.exp (Complex.I * (k:ℂ) * (θ:ℂ))‖^4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
