import Mathlib

set_option autoImplicit false

theorem msl_rh_row_as_monotonicity_052 (r : Nat -> Real) (hr : forall k, 0 < r k) : (forall k : Nat, 1 <= k -> r k * (2*(k:Real) - 1) <= r (k-1) * (2*(k:Real) + 1)) <-> (forall k : Nat, 1 <= k -> r k / (2*(k:Real) + 1) <= r (k-1) / (2*(k:Real) - 1)) := by
  constructor <;> intro h k hk
  · have hk1 : (0:Real) < 2*(k:Real) - 1 := by
      have : (1:Real) <= (k:Real) := by exact_mod_cast hk
      linarith
    have hk2 : (0:Real) < 2*(k:Real) + 1 := by positivity
    rw [div_le_div_iff hk2 hk1]
    nlinarith [h k hk]
  · have hk1 : (0:Real) < 2*(k:Real) - 1 := by
      have : (1:Real) <= (k:Real) := by exact_mod_cast hk
      linarith
    have hk2 : (0:Real) < 2*(k:Real) + 1 := by positivity
    have := h k hk
    rw [div_le_div_iff hk2 hk1] at this
    nlinarith [this]
