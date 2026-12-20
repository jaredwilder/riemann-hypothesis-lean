import Mathlib



theorem SeqAttack_rh_firehose_msl_rh_curvature_sign_argument_079_w2T0 (E Dd Bp FB : Real) (hE : 0 < E) (hD : 0 < Dd) (hBp : Bp * (Dd * Dd) = -(96 * Real.pi * E)) (hFB : FB * Dd = 36 * Dd + 48) (hpi : 0 < Real.pi) : Bp < 0 ∧ 0 < FB ∧ Bp < FB := by
  have hpos : 0 < 96 * Real.pi * E := mul_pos (mul_pos (by norm_num) hpi) hE; have hDD : 0 < Dd * Dd := mul_pos hD hD; have hBp0 : Bp < 0 := (by by_contra h; have h' : 0 ≤ Bp := not_lt.mp h; linarith [mul_nonneg h' hDD.le]); have hFB0 : 0 < FB := (by by_contra h; have h' : FB ≤ 0 := not_lt.mp h; linarith [mul_nonneg (neg_nonneg.mpr h') hD.le]); exact ⟨hBp0, hFB0, lt_trans hBp0 hFB0⟩
