import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_boundary_comparison_069 (P S C r k : Real) (hr : 0 < r) (hk : 0 < k) (hDJ : C = P + S) (hP : 0 < P) (hbnd : (k + r) * P = k * C) : r * P = k * S := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_boundary_comparison_069
