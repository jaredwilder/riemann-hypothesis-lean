import Mathlib

theorem mg_weil_psi_nonneg_6200b1a639 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Real.log (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
