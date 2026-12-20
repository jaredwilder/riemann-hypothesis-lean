import Mathlib

theorem log2_cast : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)]; norm_num

theorem two_cpow_neg_re (s : ℂ) :
    ((2:ℂ) ^ (-s)).re = (2:ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) := by
  rw [Complex.cpow_def_of_ne_zero (two_ne_zero), log2_cast, Complex.exp_re]
  have e1 : (((Real.log 2 : ℝ) : ℂ) * -s).re = Real.log 2 * -s.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  have e2 : (((Real.log 2 : ℝ) : ℂ) * -s).im = -(s.im * Real.log 2) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  rw [e1, e2, Real.cos_neg, Real.rpow_def_of_pos (by norm_num)]

theorem two_cpow_neg_im (s : ℂ) :
    ((2:ℂ) ^ (-s)).im = -((2:ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2)) := by
  rw [Complex.cpow_def_of_ne_zero (two_ne_zero), log2_cast, Complex.exp_im]
  have e1 : (((Real.log 2 : ℝ) : ℂ) * -s).re = Real.log 2 * -s.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  have e2 : (((Real.log 2 : ℝ) : ℂ) * -s).im = -(s.im * Real.log 2) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]; ring
  rw [e1, e2, Real.sin_neg, Real.rpow_def_of_pos (by norm_num)]; ring

theorem main2_eq (s : ℂ) (h1 : s ≠ 1) :
    ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + (2:ℂ) ^ (-s) * (s + 1)) / (s - 1) := by
  have hs : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have h2 : (2:ℂ) ^ (1 - s) = 2 * (2:ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have h3 : 1 / (2:ℂ) ^ s = (2:ℂ) ^ (-s) := by rw [Complex.cpow_neg, one_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add,
    Complex.one_cpow, Nat.cast_ofNat]
  rw [show (1:ℂ) + 1 = 2 by norm_num, h3, h2]
  field_simp
  ring

#print axioms two_cpow_neg_re
#print axioms two_cpow_neg_im
#print axioms main2_eq
