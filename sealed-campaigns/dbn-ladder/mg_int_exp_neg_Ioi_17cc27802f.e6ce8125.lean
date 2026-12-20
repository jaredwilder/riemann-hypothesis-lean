import Mathlib

theorem mg_int_exp_neg_Ioi_17cc27802f  : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
  exact integrableOn_exp_neg_Ioi 0
