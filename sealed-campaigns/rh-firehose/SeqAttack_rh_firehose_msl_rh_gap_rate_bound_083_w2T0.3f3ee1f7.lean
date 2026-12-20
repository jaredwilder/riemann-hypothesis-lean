import Mathlib



theorem SeqAttack_rh_firehose_msl_rh_gap_rate_bound_083_w2T0 (g : Real -> Real) (c g0 s : Real) (hc : 0 < c) (hg0 : g 0 = g0) (hg0pos : 0 ≤ g0) (hs : s = g0 / c + 1) (hrate : g (-s) ≤ g 0 - c * s) : g (-s) < 0 := by
  have hc0 : c ≠ 0 := ne_of_gt hc; have key : c * (g0 / c) = g0 := (by rw [mul_div_assoc']; exact mul_div_cancel_left₀ g0 hc0); have hcs : c * s = g0 + c := (by rw [hs, mul_add, key, mul_one]); rw [hg0, hcs] at hrate; linarith
