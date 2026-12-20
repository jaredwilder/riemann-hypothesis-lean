import Mathlib

/-!
  Jared Wilder — RH-L06, October 27, 2026.

  CANDIDATE, NOT YET LEAN-CHECKED IN THIS AUDIT.
  This is deliberately a stand-alone bridge lemma parameterized by the two
  exact previously recorded CLEAN theorem signatures. Once the checker accepts
  it, compose with:

    zero_free_all_heights_from_archive zeta_zero_free_region
      (zeta_zero_free_band (2 : ℝ))

  The underlying de la Vallée-Poussin theorem is classical; this file is a
  reproducibility/composition target, not an RH proof or novelty priority claim.
-/

theorem zero_free_all_heights_from_archive
    (hHigh : ∃ c_h : ℝ, 0 < c_h ∧
      ∀ σ t : ℝ, 2 ≤ |t| →
        1 - c_h / Real.log |t| < σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0)
    (hBand : ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℂ, |s.im| ≤ (2 : ℝ) →
        1 - δ ≤ s.re → riemannZeta s ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ σ t : ℝ, 1 - c / Real.log (|t| + 2) ≤ σ →
        riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨c_h, hc_h, high⟩ := hHigh
  obtain ⟨δ, hδ, band⟩ := hBand
  let c : ℝ := min c_h (δ * Real.log 2) / 2
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hminpos : 0 < min c_h (δ * Real.log 2) :=
    lt_min hc_h (mul_pos hδ hlog2)
  have hc : 0 < c := by dsimp [c]; linarith
  refine ⟨c, hc, ?_⟩
  intro σ t hσ
  have hL : 0 < Real.log (|t| + 2) :=
    Real.log_pos (by have := abs_nonneg t; linarith)
  have hlog2le : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by have := abs_nonneg t; linarith)
  have hcδ : c ≤ δ * Real.log 2 / 2 := by
    dsimp [c]
    have hh := min_le_right c_h (δ * Real.log 2)
    linarith
  have hcsmall : c < δ * Real.log (|t| + 2) := by
    have hmul := mul_le_mul_of_nonneg_left hlog2le (le_of_lt hδ)
    nlinarith [mul_pos hδ hlog2]
  have hfraclow : c / Real.log (|t| + 2) < δ :=
    (div_lt_iff₀ hL).2 hcsmall
  by_cases hlow : |t| ≤ 2
  · have hδσ : 1 - δ ≤ σ := by linarith
    apply band ((σ : ℂ) + (t : ℂ) * Complex.I)
    · simpa using hlow
    · simpa using hδσ
  · have ht : 2 ≤ |t| := by linarith
    have hlogt : 0 < Real.log |t| :=
      Real.log_pos (by linarith)
    have hloglt : Real.log |t| < Real.log (|t| + 2) :=
      Real.log_lt_log (by linarith) (by linarith)
    have hcc : c < c_h := by
      dsimp [c]
      have hh := min_le_left c_h (δ * Real.log 2)
      linarith
    have hcross : c * Real.log |t| <
        c_h * Real.log (|t| + 2) := by
      calc
        c * Real.log |t| < c_h * Real.log |t| :=
          mul_lt_mul_of_pos_right hcc hlogt
        _ < c_h * Real.log (|t| + 2) :=
          mul_lt_mul_of_pos_left hloglt hc_h
    have hfrac : c / Real.log (|t| + 2) <
        c_h / Real.log |t| :=
      (div_lt_div_iff₀ hL hlogt).2 hcross
    apply high σ t ht
    linarith

#print axioms zero_free_all_heights_from_archive
