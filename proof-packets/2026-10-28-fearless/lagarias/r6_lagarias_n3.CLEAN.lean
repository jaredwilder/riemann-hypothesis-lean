import Mathlib
theorem r6_lagarias_n3 : (∑ d ∈ Nat.divisors 3, (d:ℝ)) ≤ (11/6:ℝ) + Real.exp (11/6) * Real.log (11/6) := by
  have hs : (∑ d ∈ Nat.divisors 3, (d:ℝ)) = 4 := by rw [show Nat.divisors 3 = {1, 3} from by decide]; norm_num
  have hL : (10/17:ℝ) ≤ Real.log (11/6) := by
    have h := Real.hasSum_log_one_add_inv (show (0:ℝ) < 6/5 by norm_num)
    have e : (1 + ((6:ℝ)/5)⁻¹) = 11/6 := by norm_num
    rw [e] at h
    have := le_hasSum h 0 (fun j _ => by positivity)
    norm_num at this
    linarith
  have hE : (5.9:ℝ) ≤ Real.exp (11/6) := by
    have h1 : (1:ℝ) + 5/6 + (5/6)^2/2 ≤ Real.exp (5/6) := Real.quadratic_le_exp_of_nonneg (by norm_num)
    have h2 : (2.718:ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have e : Real.exp (11/6) = Real.exp 1 * Real.exp (5/6) := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith [Real.exp_pos 1, Real.exp_pos (5/6)]
  rw [hs]
  nlinarith [Real.exp_pos (11/6)]
#print axioms r6_lagarias_n3
