import Mathlib

theorem mg_L03_strip_nonempty_8dda1cb0be  : ∀ θ : ℝ, θ < 1 → ∃ x : ℝ, θ < x ∧ x < 1 := by
  (expose_names; exact exists_between h)
