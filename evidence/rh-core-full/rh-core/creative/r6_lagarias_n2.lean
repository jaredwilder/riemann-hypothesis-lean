import Mathlib
theorem r6_lagarias_n2 : (∑ d ∈ Nat.divisors 2, (d:ℝ)) ≤ (3/2:ℝ) + Real.exp (3/2) * Real.log (3/2) := by
  have hs : (∑ d ∈ Nat.divisors 2, (d:ℝ)) = 3 := by rw [show Nat.divisors 2 = {1, 2} from by decide]; norm_num
  have hL : (2/5:ℝ) ≤ Real.log (3/2) := by
    have h := Real.hasSum_log_one_add_inv (show (0:ℝ) < 2 by norm_num)
    have e : (1 + (2:ℝ)⁻¹) = 3/2 := by norm_num
    rw [e] at h
    have := le_hasSum h 0 (fun j _ => by positivity)
    norm_num at this
    linarith
  have hE : (4.4:ℝ) ≤ Real.exp (3/2) := by
    have h1 : (1:ℝ) + 1/2 + (1/2)^2/2 ≤ Real.exp (1/2) := Real.quadratic_le_exp_of_nonneg (by norm_num)
    have h2 : (2.718:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have e : Real.exp (3/2) = Real.exp 1 * Real.exp (1/2) := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_pos 1, Real.exp_pos (1/2)]
  rw [hs]
  nlinarith [Real.exp_pos (3/2)]
#print axioms r6_lagarias_n2
