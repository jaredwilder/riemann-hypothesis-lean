import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_monotone_range_ceiling_086 (E : Real -> Real) (a b : Real) (hab : a ≤ b) (hmono : ∀ x y : Real, a ≤ x → x ≤ y → y ≤ b → E y ≤ E x) (B : Real) (hB : E a ≤ B) : ∀ x : Real, a ≤ x → x ≤ b → E x ≤ B := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_monotone_range_ceiling_086
