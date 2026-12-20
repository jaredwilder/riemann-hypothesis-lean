import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_pointwise_coordinate_restates_001 (IsZero : Real → Prop) (IsSimple : Real → Prop) (G : Real → Real) (hnn : ∀ x, 0 ≤ G x) (hco : ∀ x, IsZero x → (G x = 0 ↔ ¬ IsSimple x)) : (∀ x, IsZero x → 0 < G x) ↔ (∀ x, IsZero x → IsSimple x) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_pointwise_coordinate_restates_001
