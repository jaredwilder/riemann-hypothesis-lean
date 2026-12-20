import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_hinge_telescope_atom_080 (r1 r2 r3 r4 : Real) (h1 : 0 < r4) (h2 : r4 ≤ r3) (h3 : r3 ≤ r2) (h4 : r2 ≤ r1) : r3 * r4 ≤ r1 * r2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_hinge_telescope_atom_080
