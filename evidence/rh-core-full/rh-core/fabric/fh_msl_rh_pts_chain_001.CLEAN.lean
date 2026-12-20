import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_pts_chain_001 (L : Real) (RiemannHyp : Prop) (hDBN : RiemannHyp <-> L <= 0) (hRodgersTao : 0 <= L) (hPTS : Not (0 < L)) : RiemannHyp := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_pts_chain_001
