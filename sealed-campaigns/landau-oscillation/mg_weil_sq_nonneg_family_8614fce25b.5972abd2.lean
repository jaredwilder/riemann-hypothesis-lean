import Mathlib

theorem mg_weil_sq_nonneg_family_8614fce25b  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (k : ℝ) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
