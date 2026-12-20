import Mathlib

theorem mg_rad_transfer_hS_implies_gap_6b0ab72fc7 (hS : ∀ x : ℝ, 599 ≤ x → |(∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) (x : ℝ) (hx : 599 ≤ x) : |(∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
