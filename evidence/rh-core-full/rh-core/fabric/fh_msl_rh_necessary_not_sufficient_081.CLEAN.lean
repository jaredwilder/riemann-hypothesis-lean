import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_necessary_not_sufficient_081 (Obj : Type) (Crit RealRooted : Obj -> Prop) (w : Obj) (hw1 : Crit w) (hw2 : ¬ RealRooted w) : ¬ (∀ x : Obj, Crit x → RealRooted x) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_necessary_not_sufficient_081
