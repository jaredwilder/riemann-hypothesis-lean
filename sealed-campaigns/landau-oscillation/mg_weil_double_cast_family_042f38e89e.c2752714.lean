import Mathlib

theorem mg_weil_double_cast_family_042f38e89e  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (2 : ℝ) * (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
