import Mathlib

set_option autoImplicit false

theorem msl_rh_smallest_adversary_on_line_only_154 (d t u v : ℝ) (hs : u + v = 2*t^2 - 2*d^2) (hp : u * v = (d^2 + t^2)^2) (ht : t ≠ 0) : d = 0 := by
  by_contra hd
  have hsq : (u - v)^2 = -16 * d^2 * t^2 := by
    have : (u - v)^2 = (u + v)^2 - 4*(u*v) := by ring
    rw [this, hs, hp]; ring
  have h1 : (0:ℝ) ≤ (u - v)^2 := sq_nonneg _
  have h2 : 0 < d^2 := by positivity
  have h3 : 0 < t^2 := by positivity
  nlinarith [hsq, h1, h2, h3]
