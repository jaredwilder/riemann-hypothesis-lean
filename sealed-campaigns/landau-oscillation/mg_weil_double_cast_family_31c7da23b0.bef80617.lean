import Mathlib

theorem mg_weil_double_cast_family_31c7da23b0  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (4 : ℝ) * (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
