import Mathlib



set_option maxHeartbeats 400000 in
theorem SeqAttack_rh_firehose_msl_rh_square_free_entry_068_w1B0 (P S C r k : Real) (hDJ : C = P + S) : (k + r) * P <= k * C <-> r * P <= k * S := by
  subst hDJ; constructor <;> intro h <;> linarith

#print axioms SeqAttack_rh_firehose_msl_rh_square_free_entry_068_w1B0
