import Mathlib

theorem mg_weil_sum_sq_nonneg_a26796948f (s : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ ∑ i ∈ s, (c i) ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
