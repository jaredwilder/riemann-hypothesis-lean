import Mathlib

set_option autoImplicit false

theorem msl_rh_undersampled_phase_107 (acc truth : Real) (hacc : |acc| ≤ Real.pi) (hbig : 2 * Real.pi < |truth|) : acc ≠ truth := by
  intro h
  rw [h] at hacc
  have : (0:Real) < Real.pi := Real.pi_pos
  linarith
