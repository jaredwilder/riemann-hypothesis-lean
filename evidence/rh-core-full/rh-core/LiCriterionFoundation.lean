import Mathlib

lemma li_sq_key (ρ : ℂ) : ‖ρ - 1‖ ^ 2 - ‖ρ‖ ^ 2 = 1 - 2 * ρ.re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

lemma li_norm_le_iff (ρ : ℂ) : ‖ρ - 1‖ ≤ ‖ρ‖ ↔ 1/2 ≤ ρ.re := by
  have hk := li_sq_key ρ
  have ha := norm_nonneg (ρ - 1)
  have hb := norm_nonneg ρ
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

lemma li_mod_le_one_iff {ρ : ℂ} (h : ρ ≠ 0) : ‖1 - 1/ρ‖ ≤ 1 ↔ 1/2 ≤ ρ.re := by
  have e : 1 - 1/ρ = (ρ - 1)/ρ := by rw [sub_div, div_self h]
  have hpos : 0 < ‖ρ‖ := norm_pos_iff.mpr h
  rw [e, norm_div, div_le_one hpos]
  exact li_norm_le_iff ρ

lemma li_mod_eq_one_iff {ρ : ℂ} (h : ρ ≠ 0) : ‖1 - 1/ρ‖ = 1 ↔ ρ.re = 1/2 := by
  have e : 1 - 1/ρ = (ρ - 1)/ρ := by rw [sub_div, div_self h]
  have hpos : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [e, norm_div, div_eq_one_iff_eq hpos]
  have hk := li_sq_key ρ
  have ha := norm_nonneg (ρ - 1)
  have hb := norm_nonneg ρ
  constructor
  · intro h2
    rw [h2] at hk
    linarith
  · intro h2
    have hsq : ‖ρ - 1‖ ^ 2 - ‖ρ‖ ^ 2 = 0 := by rw [hk, h2]; ring
    have hprod : (‖ρ - 1‖ - ‖ρ‖) * (‖ρ - 1‖ + ‖ρ‖) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hprod with h3 | h3
    · linarith
    · linarith

lemma li_pair_on_line {ρ : ℂ} (h : ρ.re = 1/2) (n : ℕ) :
    0 ≤ (1 - (1 - 1/ρ)^n).re := by
  have hρ : ρ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at h
    norm_num at h
  have hw : ‖1 - 1/ρ‖ = 1 := (li_mod_eq_one_iff hρ).mpr h
  have hn : ‖(1 - 1/ρ)^n‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hle : ((1 - 1/ρ)^n).re ≤ 1 := by
    have := Complex.re_le_norm ((1 - 1/ρ)^n)
    linarith
  rw [Complex.sub_re, Complex.one_re]
  linarith

lemma li_zero_reflect {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    1 - 1/(1 - ρ) = 1 / (1 - 1/ρ) := by
  have hA : ρ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hB : 1 - ρ ≠ 0 := by
    intro h
    apply hA
    linear_combination -h
  have e1 : 1 - 1/ρ = (ρ - 1)/ρ := by rw [sub_div, div_self h0]
  rw [e1, one_div_div]
  field_simp
  ring

#print axioms li_sq_key
#print axioms li_norm_le_iff
#print axioms li_mod_le_one_iff
#print axioms li_mod_eq_one_iff
#print axioms li_pair_on_line
#print axioms li_zero_reflect
