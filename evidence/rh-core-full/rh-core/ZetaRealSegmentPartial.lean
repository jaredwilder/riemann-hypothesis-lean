import Mathlib
open Complex

/-- Partial 1: on (0,1) the real zeta value is nonzero exactly when the completed zeta value is. -/
theorem neg01_zeta_ne_zero_iff_completed {x : ℝ} (h0 : 0 < x) :
    riemannZeta (x : ℂ) ≠ 0 ↔ completedRiemannZeta (x : ℂ) ≠ 0 := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hre : 0 < ((x : ℂ)).re := by simpa using h0
  constructor
  · intro h hc
    apply h
    rw [riemannZeta_def_of_ne_zero hx, hc, zero_div]
  · intro h hz
    rw [riemannZeta_def_of_ne_zero hx] at hz
    rcases div_eq_zero_iff.mp hz with h' | h'
    · exact h h'
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hre h'

/-- Partial 2: the eta-factor 1 - 2^(1-x) is strictly negative on (0,1). -/
theorem neg01_eta_factor_neg {x : ℝ} (h1 : x < 1) :
    (1 : ℝ) - (2 : ℝ) ^ (1 - x) < 0 := by
  have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
  linarith

#print axioms neg01_zeta_ne_zero_iff_completed
#print axioms neg01_eta_factor_neg
