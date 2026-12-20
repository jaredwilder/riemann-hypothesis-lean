import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_uninformative_test_091 (Obj Approx : Type) (app : Obj -> Approx) (T : Approx -> Prop) (P : Obj -> Prop) (hconst : ∀ a : Approx, ¬ T a) : (∀ o : Obj, ¬ T (app o)) ∧ ¬ (∃ o1 o2 : Obj, P o1 ∧ ¬ P o2 ∧ (T (app o1) ↔ ¬ T (app o2))) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_uninformative_test_091
