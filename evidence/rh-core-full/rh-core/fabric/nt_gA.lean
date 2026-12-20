import Mathlib

theorem nt_norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem nt_Gamma_le_two {x : ℝ} (hx : 2 ≤ x) :
    Real.Gamma x ≤ Real.exp ((x + 1) * Real.log (x + 1)) := by
  have hxn : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hn1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmono : Real.Gamma x ≤ Real.Gamma ((⌈x⌉₊ : ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at hmono
  have hf : ((⌈x⌉₊).factorial : ℝ) ≤ (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ := by
    exact_mod_cast Nat.factorial_le_pow ⌈x⌉₊
  have hp : (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ ≤ (x + 1) ^ ⌈x⌉₊ := pow_le_pow_left₀ (by positivity) hn1.le _
  have he : (x + 1) ^ ⌈x⌉₊ = Real.exp (⌈x⌉₊ * Real.log (x + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hl : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hE : Real.exp (⌈x⌉₊ * Real.log (x + 1)) ≤ Real.exp ((x + 1) * Real.log (x + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn1.le hl)
  linarith

theorem nt_Gamma_le {x : ℝ} (hx : 1/4 ≤ x) :
    Real.Gamma x ≤ 4 * Real.exp ((x + 3) * Real.log (x + 3)) := by
  have h1 : Real.Gamma (x + 2) = (x + 1) * (x * Real.Gamma x) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one (by linarith)]
  have h2 := nt_Gamma_le_two (x := x + 2) (by linarith)
  rw [show x + 2 + 1 = x + 3 by ring, h1] at h2
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < x)
  have h3 : 1/4 ≤ x * (x + 1) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h3) hg.le]

#print axioms nt_Gamma_le
#print axioms nt_norm_Gamma_le
