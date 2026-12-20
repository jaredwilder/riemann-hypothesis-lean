import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_determinant_does_not_imply_simplicity_003 (Obj : Type) (DetPositive : Obj → Prop) (AllZerosSimple : Obj → Prop) (w : Obj) (hdet : DetPositive w) (hnotsimple : ¬ AllZerosSimple w) : ¬ (∀ z, DetPositive z → AllZerosSimple z) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_determinant_does_not_imply_simplicity_003
