import Mathlib

open Real

-- T1: zeta(-1) = -1/12
theorem t1_zeta_neg_one : riemannZeta (-1) = -1/12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [bernoulli_two] at h
  linear_combination h
#print axioms t1_zeta_neg_one

-- T2: zeta(-3) = 1/120
theorem t2_zeta_neg_three : riemannZeta (-3) = 1/120 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 3
  have h4 : bernoulli 4 = -1/30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (4:ℕ) ≠ 1), bernoulli'_four]
  norm_num [h4] at h
  linear_combination h
#print axioms t2_zeta_neg_three

-- T4: zeta(-(2k+1)) is nonzero, via the functional equation at s = 2k+2
theorem t4_zeta_neg_odd_ne_zero (k : ℕ) : riemannZeta (-((2*k+1 : ℕ) : ℂ)) ≠ 0 := by
  intro h0
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hs : ∀ n : ℕ, (2*(k:ℂ)+2) ≠ -(n:ℂ) := by
    intro n h
    have h2 := congrArg Complex.re h
    simp at h2
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hs' : (2*(k:ℂ)+2) ≠ 1 := by
    intro h
    have h2 := congrArg Complex.re h
    simp at h2 <;> linarith
  have key := riemannZeta_one_sub hs hs'
  have e : (1 - (2*(k:ℂ)+2)) = -((2*k+1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [e, h0] at key
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb0 : (2 * ((Real.pi : ℝ) : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hp : (2 * ((Real.pi : ℝ) : ℂ)) ^ (-(2*(k:ℂ)+2)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hb0]
    exact Complex.exp_ne_zero _
  have hG : Complex.Gamma (2*(k:ℂ)+2) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simp <;> linarith
  have hz : riemannZeta (2*(k:ℂ)+2) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp <;> linarith
  have hc : Complex.cos (((Real.pi : ℝ) : ℂ) * (2*(k:ℂ)+2) / 2) ≠ 0 := by
    rw [Complex.cos_ne_zero_iff]
    intro m hm
    have h1 : (2*(k:ℂ)+2) = 2*(m:ℂ)+1 := by
      apply mul_left_cancel₀ hpi
      linear_combination 2*hm
    have h2 : (2*(k:ℤ)+2 : ℤ) = 2*m+1 := by exact_mod_cast h1
    omega
  exact absurd key.symm (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) hG) hc) hz)
#print axioms t4_zeta_neg_odd_ne_zero

-- T5: zeta(6) = pi^6/945
theorem t5_zeta_six : riemannZeta 6 = (Real.pi : ℂ)^6/945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1/42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6:ℕ) ≠ 1)]
    norm_num [bernoulli', Finset.sum_range_succ]
  norm_num [Nat.factorial, hb] at h
  linear_combination h
#print axioms t5_zeta_six
