import Mathlib
theorem r6_log_32 : (2/5:ℝ) ≤ Real.log (3/2) := by
  have h := Real.hasSum_log_one_add_inv (show (0:ℝ) < 2 by norm_num)
  have e : (1 + (2:ℝ)⁻¹) = 3/2 := by norm_num
  rw [e] at h
  have := le_hasSum h 0 (fun j _ => by positivity)
  norm_num at this
  linarith
#print axioms r6_log_32
