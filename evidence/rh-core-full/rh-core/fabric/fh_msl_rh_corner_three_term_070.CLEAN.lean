import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_corner_three_term_070 (a0 a1 a2 : Real) (h0 : 0 < a0) (hD2 : 0 < a1 * a1 - a0 * a2) : (1 * (a1 * a1) < (1 + 1) * (a1 * a1 - a0 * a2)) <-> (2 * (a0 * a2) < a1 * a1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_corner_three_term_070
