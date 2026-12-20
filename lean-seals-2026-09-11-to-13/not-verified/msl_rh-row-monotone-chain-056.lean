import Mathlib

set_option autoImplicit false

theorem msl_rh_row_monotone_chain_056 (v : Nat -> Real) (K : Nat) (hstep : forall k, 1 <= k -> k <= K -> v k <= v (k-1)) (hpos : forall k, 0 < v k) : forall k, k <= K -> v k <= v 0 := by
  intro k
  induction k with
  | zero => intro _; le_refl (v 0) |> fun h => h
  | succ n ih =>
    intro hk
    have h1 : v (n+1) <= v n := by
      have := hstep (n+1) (by omega) hk
      simpa using this
    have h2 : v n <= v 0 := ih (by omega)
    linarith
