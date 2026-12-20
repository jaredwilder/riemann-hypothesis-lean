import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_li_modulus_offline_k56  : ∀ (β γ : ℝ), 0 < β ^ 2 + γ ^ 2 → (β ^ 2 + γ ^ 2 < (1 - β) ^ 2 + γ ^ 2 ↔ β < 1 / 2) ∧ ((1 - β) ^ 2 + γ ^ 2 = β ^ 2 + γ ^ 2 ↔ β = 1 / 2) := by
  intro β γ _
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith
