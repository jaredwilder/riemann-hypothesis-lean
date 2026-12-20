import Mathlib

theorem mg_an_radical_zero_free_real_part_7ed9e38d14  : ∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0 := by
  (expose_names; exact riemannZeta_ne_zero_of_one_le_re h)
