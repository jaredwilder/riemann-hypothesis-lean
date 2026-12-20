import Mathlib

set_option maxHeartbeats 400000

import Mathlib.Order.Filter.Basic
theorem bank_0 (s : ℂ) (h : ‖s - 3 / 2‖ < 3 / 2) : 0 < s.re ∧ |s.im| < 3 / 2 := by
  exact have e1 : (s - 3/2).re = s.re - 3/2 := by norm_num
  have e2 : (s - 3/2).im = s.im := by norm_num
  have h1 := Complex.abs_re_le_norm (s - 3/2)
  have h2 := Complex.abs_im_le_norm (s - 3/2)
  Filter.EventuallyEq.rw [e1] at h1
  Filter.EventuallyEq.rw [e2] at h2
  have h3 : |s.re - 3/2| < 3/2 := lt_of_le_of_lt h1 h
  have h4 : |s.im| < 3/2 := lt_of_le_of_lt h2 h
  exact ⟨by linarith [abs_lt.mp h3], h4⟩

theorem bank_1 (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) : riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  exact have hs : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre : s.re = -(n:ℝ) := by Filter.EventuallyEq.rw [hn]; simp
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    Filter.EventuallyEq.rw [h] at h1
    norm_num at h1
  Filter.EventuallyEq.rw [riemannZeta_one_sub hs]
  swap
  · exact hs1
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hpi : (↑π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hX : (2 * (↑π : ℂ)) ^ (-s) ≠ 0 := by
    intro h
    Filter.EventuallyEq.rw [Complex.cpow_eq_zero_iff] at h
    exact (mul_ne_zero two_ne_zero hpi) h.1
  have hc : Complex.cos (↑π * s / 2) ≠ 0 := by
    intro hc0
    Filter.EventuallyEq.rw [Complex.cos_eq_zero_iff] at hc0
    obtain ⟨k, hk⟩ := hc0
    have h3 : (↑π : ℂ) * (s - (2 * (k:ℂ) + 1)) = 0 := by linear_combination 2 * hk
    have h4 : s - (2 * (k:ℂ) + 1) = 0 := (mul_eq_zero.mp h3).resolve_left hpi
    have h5 : s = 2 * (k:ℂ) + 1 := by linear_combination h4
    have h6 : s.re = 2 * (k:ℝ) + 1 := by Filter.EventuallyEq.rw [h5]; simp
    Filter.EventuallyEq.rw [h6] at h0 h1
    have a : (-1:ℝ) < (k:ℝ) := by linarith
    have b : (k:ℝ) < 0 := by linarith
    have c : (-1:ℤ) < k := by exact_mod_cast a
    have d : k < 0 := by exact_mod_cast b
    omega
  have hA : 2 * (2 * (↑π : ℂ)) ^ (-s) * Complex.cos (↑π * s / 2) * Complex.Gamma s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hX) hc) hG
  constructor
  · intro h
    simpa [mul_eq_zero, hX, hc, hG] using h
  · intro h
    simp [h]

theorem bank_2 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem compose_rh_disk_3_2_T  : ∀ s : ℂ, ‖s - 3 / 2‖ < 3 / 2 → s ≠ 1 → riemannZeta s ≠ 0 := by
  first
  | (exact bank_0)
  | (simpa using bank_0)
  | (exact bank_0 _)
  | (exact bank_1)
  | (simpa using bank_1)
  | (exact bank_1 _)
  | (exact bank_2)
  | (simpa using bank_2)
  | (exact bank_2 _)
  | (exact bank_0 ‹_›)
  | (exact (bank_0).mp ‹_›)
  | (exact (bank_0).mpr ‹_›)
  | (exact bank_0 (by assumption))
  | (simpa using bank_0 ‹_›)
  | (exact bank_1 ‹_›)
  | (exact (bank_1).mp ‹_›)
  | (exact (bank_1).mpr ‹_›)
  | (exact bank_1 (by assumption))
  | (simpa using bank_1 ‹_›)
  | (exact bank_2 ‹_›)
  | (exact (bank_2).mp ‹_›)
  | (exact (bank_2).mpr ‹_›)
  | (exact bank_2 (by assumption))
  | (simpa using bank_2 ‹_›)
  | (linarith [bank_0, bank_1, bank_2])

#print axioms compose_rh_disk_3_2_T
