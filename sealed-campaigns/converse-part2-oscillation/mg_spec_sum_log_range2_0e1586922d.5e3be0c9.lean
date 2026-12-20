import Mathlib

theorem mg_spec_sum_log_range2_0e1586922d  : (∑ p ∈ Finset.filter Nat.Prime (Finset.range 2), Real.log p) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
