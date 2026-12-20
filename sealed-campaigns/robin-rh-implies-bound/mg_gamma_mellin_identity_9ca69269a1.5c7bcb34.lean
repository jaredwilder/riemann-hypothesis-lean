import Mathlib

theorem mg_gamma_mellin_identity_9ca69269a1 (s : ℝ) (hs : 0 < s) : ∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x^(s-1) = Real.Gamma s := by
  intros; exact?
