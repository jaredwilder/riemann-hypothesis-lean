import Mathlib



theorem SeqAttack_rh_firehose_msl_rh_exponential_defect_factorial_077_w1B1 (j : Nat) : (j + 2) * (Nat.factorial j * Nat.factorial (j+2)) = (j+2) * (Nat.factorial (j+1) * Nat.factorial (j+1)) + Nat.factorial j * Nat.factorial (j+2) := by
  simp [Nat.factorial] <;> ring
