import Mathlib

theorem mg_weil_square_is_positive_test_634c81d74d (g : ℝ → ℝ) (x : ℝ) : 0 ≤ (g x) * (g x) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
