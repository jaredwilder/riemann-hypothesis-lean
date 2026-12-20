set_option autoImplicit false

theorem msl_rh_order_one_normalization_identity_022 (f : Nat -> Nat) (hf : forall n, f (n + 1) = (n + 1) * f n) (n : Nat) : (n + 2) * (f (n + 1) * f (n + 1)) = (n + 1) * (f n * f (n + 2)) := by
  have h1 : f (n + 1) = (n + 1) * f n := hf n
  have h2 : f (n + 2) = (n + 2) * f (n + 1) := hf (n + 1)
  rw [h2, h1]
  ac_rfl
