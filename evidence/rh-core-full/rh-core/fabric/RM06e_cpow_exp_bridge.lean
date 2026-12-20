import Mathlib

set_option maxHeartbeats 800000

open Complex

/-- the Dirichlet-to-exponential bridge, whole: (n+1)^(-s) = (n+1)^(-(σ0+1)) · exp(log(n+1) · ((σ0+1) - s)). -/
theorem RM06_cpow_exp_bridge (n : ℕ) (σ0 : ℝ) (s : ℂ) :
    (((n + 1 : ℕ) : ℂ)) ^ (-s)
      = ((((n + 1 : ℕ) : ℝ) ^ (-(σ0 + 1)) : ℝ) : ℂ)
        * Complex.exp (((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (((σ0 + 1 : ℝ) : ℂ) - s)) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlog : Complex.log (((n + 1 : ℕ) : ℂ)) = ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
    rw [show (((n + 1 : ℕ) : ℂ)) = ((((n + 1 : ℕ) : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hpos.le).symm
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms RM06_cpow_exp_bridge
