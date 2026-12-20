import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_truncation_artifact_078 (p q r t : Real) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (ht : 0 < t) (hneg : p * 0 - q * r < 0) (hbig : q * r < p * t) : p * 0 - q * r < 0 ∧ 0 < p * t - q * r := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_truncation_artifact_078
