import Mathlib
theorem r6_lagarias_n12 : (∑ d ∈ Nat.divisors 12, (d:ℝ)) ≤ (86021/27720:ℝ) + Real.exp (86021/27720) * Real.log (86021/27720) := by
  have hs : (∑ d ∈ Nat.divisors 12, (d:ℝ)) = 28 := by
    rw [show Nat.divisors 12 = {1, 2, 3, 4, 6, 12} from by decide]; norm_num
  have hL2 : (2/5:ℝ) ≤ Real.log (3/2) := by
    have h := Real.hasSum_log_one_add_inv (show (0:ℝ) < 2 by norm_num)
    have e : (1 + (2:ℝ)⁻¹) = 3/2 := by norm_num
    rw [e] at h
    have := le_hasSum h 0 (fun j _ => by positivity)
    norm_num at this
    linarith
  have hl2 := Real.log_two_gt_d9
  have hlog3 : (1.093:ℝ) ≤ Real.log 3 := by
    have : Real.log 3 = Real.log 2 + Real.log (3/2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith
  have hlogH : (1.126:ℝ) ≤ Real.log (86021/27720) := by
    have e : Real.log (86021/27720) = Real.log 3 + Real.log ((86021/27720)/3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
    have hx := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < (86021/27720)/3 by norm_num)
    have hq : (0.0331:ℝ) ≤ 1 - ((86021/27720)/3)⁻¹ := by norm_num
    linarith
  have h2 : (2.718:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have e1 : Real.exp (86021/27720) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (86021/27720 - 3) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h1 : (1:ℝ) + (86021/27720 - 3) + (86021/27720 - 3)^2/2 ≤ Real.exp (86021/27720 - 3) :=
    Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hB : (1.108:ℝ) ≤ Real.exp (86021/27720 - 3) := by norm_num at h1; linarith
  have hA : (2.718:ℝ)*2.718 ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (by positivity)
  have hA3 : (2.718:ℝ)*2.718*2.718 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul hA h2 (by norm_num) (by positivity)
  have hE : (22.2:ℝ) ≤ Real.exp (86021/27720) := by
    rw [e1]
    have := mul_le_mul hA3 hB (by norm_num) (by positivity)
    norm_num at this
    nlinarith [Real.exp_pos (86021/27720 - 3)]
  rw [hs]
  have := mul_le_mul hE hlogH (by norm_num) (by positivity)
  norm_num at this ⊢
  linarith
#print axioms r6_lagarias_n12
