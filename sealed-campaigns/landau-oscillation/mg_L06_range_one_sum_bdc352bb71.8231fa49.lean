import Mathlib

theorem mg_L06_range_one_sum_bdc352bb71  : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 1 * (j : ℂ))) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
