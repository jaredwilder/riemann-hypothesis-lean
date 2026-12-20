import Mathlib
-- 1793147452
theorem r2_zero_sign_change (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn g (Set.Icc a b))
    (h1 : g a < 0) (h2 : 0 < g b) : ∃ t ∈ Set.Icc a b, g t = 0 := by
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hc (show (0:ℝ) ∈ Set.Icc (g a) (g b) from ⟨h1.le, h2.le⟩)
  exact ⟨t, ht, hft⟩
#print axioms r2_zero_sign_change
