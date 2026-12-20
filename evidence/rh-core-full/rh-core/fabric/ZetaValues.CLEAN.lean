import Mathlib

set_option maxHeartbeats 2000000

theorem b6 : bernoulli' 6 = 1/42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  have h := bernoulli'_def 6
  simp [Finset.sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, h5] at h
  rw [h]; norm_num

theorem zeta_six_value : riemannZeta 6 = (Real.pi : ℂ)^6/945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1/42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6:ℕ) ≠ 1)]
    exact b6
  norm_num [Nat.factorial, hb] at h
  linear_combination h

theorem zeta_neg_five : riemannZeta (-5) = -1/252 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 5
  have h6 : bernoulli 6 = 1/42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6:ℕ) ≠ 1)]
    exact b6
  norm_num [h6] at h
  linear_combination h

theorem zeta_trivial_zero (n : ℕ) : riemannZeta (-(2 * ((n : ℂ) + 1))) = 0 := by
  have h := riemannZeta_neg_two_mul_nat_add_one n
  simpa using h

#print axioms zeta_six_value
#print axioms zeta_neg_five
#print axioms zeta_trivial_zero
