import Mathlib

theorem mg_ea_mul_neg_left_542538ca90 (z : ℂ) (u : ℝ) : -z * (u:ℂ) = -((z:ℂ) * (u:ℂ)) := by
  exact HasDistribNeg.neg_mul z ↑u
