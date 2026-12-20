import Mathlib

theorem mg_strip_nonempty_fee38fbcc4 (θ : ℝ) (hθ : θ < 1) : ∃ x : ℝ, θ < x ∧ x < 1 := by
  exact exists_between hθ
