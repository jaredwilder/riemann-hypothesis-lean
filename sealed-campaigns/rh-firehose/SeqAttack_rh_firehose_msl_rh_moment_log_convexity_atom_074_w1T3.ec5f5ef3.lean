import Mathlib



set_option maxHeartbeats 400000 in
theorem SeqAttack_rh_firehose_msl_rh_moment_log_convexity_atom_074_w1T3 (A B u1 u2 : Real) (hA : 0 < A) (hB : 0 < B) : (A * u1 ^ 2 + B * u2 ^ 2) * (A + B) ≥ (A * u1 + B * u2) ^ 2 := by
  nlinarith [sq_nonneg (u1 - u2), mul_pos hA hB, mul_nonneg (mul_pos hA hB).le (sq_nonneg (u1 - u2))]

#print axioms SeqAttack_rh_firehose_msl_rh_moment_log_convexity_atom_074_w1T3
