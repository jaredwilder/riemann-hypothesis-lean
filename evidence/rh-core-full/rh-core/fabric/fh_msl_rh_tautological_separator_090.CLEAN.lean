import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_tautological_separator_090 (X : Type) (P : X -> Prop) (Q : X -> Prop) (hQP : ∀ x, Q x ↔ P x) : (∀ x, Q x → P x) ∧ (∀ x, P x → Q x) ∧ (∀ R : X -> Prop, (∀ x, Q x → R x) ↔ (∀ x, P x → R x)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_tautological_separator_090
