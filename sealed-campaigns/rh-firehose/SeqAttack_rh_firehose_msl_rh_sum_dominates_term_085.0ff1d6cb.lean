import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_sum_dominates_term_085 (s : Finset Nat) (f : Nat -> Real) (hf : ∀ i ∈ s, 0 ≤ f i) (a : Nat) (ha : a ∈ s) : f a ≤ ∑ i ∈ s, f i := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_sum_dominates_term_085
