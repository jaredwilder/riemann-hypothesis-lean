import Mathlib

set_option autoImplicit false

theorem msl_rh_monotone_cell_bound_049 (fa fx fb : Real) (hmono : (fa <= fx ∧ fx <= fb) ∨ (fb <= fx ∧ fx <= fa)) : min fa fb <= fx ∧ fx <= max fa fb := by
  rcases hmono with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨le_trans (min_le_left fa fb) h1, le_trans h2 (le_max_right fa fb)⟩
  · exact ⟨le_trans (min_le_right fa fb) h1, le_trans h2 (le_max_left fa fb)⟩
