import Mathlib



set_option maxHeartbeats 0 in
theorem SeqAttack_rh_firehose_msl_rh_energy_no_collision_084 (E B d : Real) (hB : 0 < B) (hd : 0 < d) (hE : E ≤ B) (hterm : 1 ≤ E * (d * d)) : 1 ≤ B * (d * d) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done) | (intros; exact?)

#print axioms SeqAttack_rh_firehose_msl_rh_energy_no_collision_084
