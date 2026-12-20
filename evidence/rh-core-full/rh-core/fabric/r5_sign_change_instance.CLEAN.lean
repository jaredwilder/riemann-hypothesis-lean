import Mathlib
theorem r5_sign_change_instance : ∃ t ∈ Set.Icc (14.13:ℝ) 14.14, t - 14.1347 = 0 := by
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show (14.13:ℝ) ≤ 14.14 by norm_num)
    ((continuous_id.sub continuous_const).continuousOn) (show (0:ℝ) ∈ Set.Icc (14.13 - 14.1347) (14.14 - 14.1347) by norm_num)
  exact ⟨t, ht, by simpa using h⟩
#print axioms r5_sign_change_instance
