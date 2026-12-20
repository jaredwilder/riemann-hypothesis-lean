import Mathlib
open HurwitzZeta
example (P : WeakFEPair ℂ) (s : ℂ) : MellinConvergent P.f_modif s := by exact?
example (P : WeakFEPair ℂ) (r : ℝ) : P.f_modif =O[Filter.atTop] (· ^ r) := by exact?
example (P : WeakFEPair ℂ) (r : ℝ) : P.f_modif =O[nhdsWithin 0 (Set.Ioi 0)] (· ^ r) := by exact?
example (s : ℂ) (h : s.re < 0) : HasMellin ((Set.Ioi 1).indicator fun t => (1:ℂ)) s (-1 / s) := by exact?
example (a s : ℂ) (h : s.re + a.re < 0) : HasMellin ((Set.Ioi 1).indicator fun t : ℝ => (t:ℂ) ^ a) s (-1 / (s + a)) := by exact?
example (x : ℝ) (hx : 0 < x) : HurwitzZeta.evenKernel 0 (1/x) = x ^ (1/2:ℝ) * HurwitzZeta.evenKernel 0 x := by exact?
#check @HurwitzZeta.continuousOn_evenKernel
#check @HurwitzZeta.evenKernel_def
example : Continuous (fun x : ℝ => HurwitzZeta.evenKernel 0 x) := by exact?
