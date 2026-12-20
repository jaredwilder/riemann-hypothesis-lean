import Mathlib



theorem SeqAttack_rh_firehose_msl_rh_criticality_no_uniform_margin_071_w2B0 (f : Nat -> Real) (hpos : ∀ k, 1 < f k) (hcrit : ∀ eps : Real, 0 < eps → ∃ k, f k < 1 + eps) : ¬ ∃ c : Real, 1 < c ∧ ∀ k, c ≤ f k := by
  intro h; obtain ⟨c, hc, hall⟩ := h; obtain ⟨k, hk⟩ := hcrit (c - 1) (sub_pos.mpr hc); have h1 : (1:Real) + (c - 1) = c := (by ring); exact absurd (hall k) (not_le.mpr (lt_of_lt_of_eq hk h1))
