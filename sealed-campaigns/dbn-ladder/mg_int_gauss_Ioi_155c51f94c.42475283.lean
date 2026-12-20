import Mathlib

theorem mg_int_gauss_Ioi_155c51f94c (b : ℝ) (hb : 0 < b) : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
  intros; exact?
