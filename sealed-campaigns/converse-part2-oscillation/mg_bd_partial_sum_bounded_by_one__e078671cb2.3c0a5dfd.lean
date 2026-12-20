import Mathlib

theorem mg_bd_partial_sum_bounded_by_one__e078671cb2 (k : ℕ) : ∑ j ∈ Finset.range 1, (-1:ℝ) ^ j * (Nat.choose k j : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
