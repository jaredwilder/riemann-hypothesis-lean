import Mathlib

set_option autoImplicit false

theorem msl_rh_row_monotone_chain_057 (v : Nat -> Real) (K : Nat) (hstep : forall n, n + 1 <= K -> v (n+1) <= v n) : forall k, k <= K -> v k <= v 0 := by
  intro k
  induction k with
  | zero => intro _; exact le_refl (v 0)
  | succ n ih =>
    intro hk
    have h1 : v (n+1) <= v n := hstep n hk
    have h2 : v n <= v 0 := ih (by omega)
    linarith
