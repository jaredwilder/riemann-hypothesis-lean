set_option autoImplicit false

theorem msl_rh_criterion_reduction_034 (m : Nat -> Nat -> Nat) (hrow : forall k, 1 <= k -> 0 < m 1 k) (hmono : forall r k, 1 <= r -> 1 <= k -> m 1 k <= m r k) : forall r k, 1 <= r -> 1 <= k -> 0 < m r k := by
  intro r k hr hk
  have h1 : 0 < m 1 k := hrow k hk
  have h2 : m 1 k <= m r k := hmono r k hr hk
  omega
