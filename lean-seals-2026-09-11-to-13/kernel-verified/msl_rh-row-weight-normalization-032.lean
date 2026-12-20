set_option autoImplicit false

theorem msl_rh_row_weight_normalization_032 (f : Nat -> Nat) (hf : forall n, f (n + 1) = (n + 1) * f n) (k : Nat) (hk : 1 <= k) : f (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * f (2 * k)) := by
  have h1 : f (2 * k + 2) = (2 * k + 2) * f (2 * k + 1) := hf (2 * k + 1)
  have h2 : f (2 * k + 1) = (2 * k + 1) * f (2 * k) := hf (2 * k)
  rw [h1, h2]
