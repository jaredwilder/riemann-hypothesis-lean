import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem check_me (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) : riemannZeta (1 - s) = 0 ↔ riemannZeta s = 0 := by
  have hs : ∀ n : ℕ, s ≠ -(n : ℂ) := by
    intro n hn
    have hre : s.re = -(n:ℝ) := by rw [hn]; simp
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    norm_num at h1
  rw [riemannZeta_one_sub hs]
  swap
  · exact hs1
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hpi : (↑π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hX : (2 * (↑π : ℂ)) ^ (-s) ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (mul_ne_zero two_ne_zero hpi) h.1
  have hc : Complex.cos (↑π * s / 2) ≠ 0 := by
    intro hc0
    rw [Complex.cos_eq_zero_iff] at hc0
    obtain ⟨k, hk⟩ := hc0
    have h3 : (↑π : ℂ) * (s - (2 * (k:ℂ) + 1)) = 0 := by linear_combination 2 * hk
    have h4 : s - (2 * (k:ℂ) + 1) = 0 := (mul_eq_zero.mp h3).resolve_left hpi
    have h5 : s = 2 * (k:ℂ) + 1 := by linear_combination h4
    have h6 : s.re = 2 * (k:ℝ) + 1 := by rw [h5]; simp
    rw [h6] at h0 h1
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

#print axioms check_me
