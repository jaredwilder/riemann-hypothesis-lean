set_option autoImplicit false

theorem msl_rh_row_weight_normalization_031 (f : Nat -> Nat) (hf : forall n, f (n + 1) = (n + 1) * f n) (k : Nat) (hk : 1 <= k) : f (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * f (2 * k)) := by
  have h1 : f (2 * k + 2) = (2 * k + 2) * f (2 * k + 1) := hf (2 * k + 1)
  have h2 : f (2 * k + 1) = (2 * k + 1) * f (2 * k) := hf (2 * k)
  have h3 : f (2 * k) = (2 * k) * f (2 * k - 1) := by
    have : 2 * k - 1 + 1 = 2 * k := by omega
    rw [← this]; exact hf (2 * k - 1)
  rw [h1, h2]
  ac_rfl
