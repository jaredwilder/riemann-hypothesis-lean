import Mathlib

def fct : Nat → Nat
  | 0 => 1
  | (n+1) => (n+1) * fct n
def Pfc : Nat → Nat
  | 0 => 1
  | (n+1) => Pfc n * fct n

theorem SeqAttack_rh_firehose_msl_rh_benchmark_telescope_core_002_w2T0 (n : Nat) : Pfc (n+2) * Pfc n = (n+1) * (Pfc (n+1) * Pfc (n+1)) := by
  have h1 : Pfc (n+1) = Pfc n * fct n := rfl; have h2 : Pfc (n+2) = Pfc (n+1) * ((n+1) * fct n) := rfl; rw [h2, h1]; ring
