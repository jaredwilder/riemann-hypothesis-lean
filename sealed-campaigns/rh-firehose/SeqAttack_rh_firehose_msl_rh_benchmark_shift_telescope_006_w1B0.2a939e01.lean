import Mathlib

def fct : Nat → Nat
  | 0 => 1
  | (n+1) => (n+1) * fct n
def G : Nat → Nat → Nat
  | k, 0 => fct k
  | k, (m+1) => G k m * fct (k+m+1)

set_option maxHeartbeats 400000 in
theorem SeqAttack_rh_firehose_msl_rh_benchmark_shift_telescope_006_w1B0 (k m : Nat) : G (k+1) m * fct k = G k m * fct (k+m+1) := by
  induction m with
    | zero => exact Nat.mul_comm _ _
    | succ m ih =>
      calc G (k+1) (m+1) * fct k = G (k+1) m * fct (k+1+m+1) * fct k := rfl
        _ = G (k+1) m * fct k * fct (k+m+1+1) := by
            rw [show k+1+m+1 = k+m+1+1 by omega]
            ring
        _ = G k m * fct (k+m+1) * fct (k+m+1+1) := by rw [ih]
        _ = G k (m+1) * fct (k+(m+1)+1) := rfl

#print axioms SeqAttack_rh_firehose_msl_rh_benchmark_shift_telescope_006_w1B0
