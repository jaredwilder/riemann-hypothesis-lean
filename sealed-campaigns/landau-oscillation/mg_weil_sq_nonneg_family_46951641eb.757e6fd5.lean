import Mathlib

theorem mg_weil_sq_nonneg_family_46951641eb  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (k : ℝ) ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
