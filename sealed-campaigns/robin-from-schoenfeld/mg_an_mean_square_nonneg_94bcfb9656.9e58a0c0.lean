import Mathlib

theorem mg_an_mean_square_nonneg_94bcfb9656 (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ ∑ n ∈ s, (f n) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
