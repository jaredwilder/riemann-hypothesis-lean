import Mathlib

open ArithmeticFunction

lemma residueClass_one_eq (n : ℕ) :
    vonMangoldt.residueClass (1 : ZMod 1) n = Λ n := by
  simp [vonMangoldt.residueClass, Subsingleton.elim ((n : ZMod 1)) 1]

lemma aux_one_eq {s : ℂ} (hs : 1 < s.re) :
    vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s
      = -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  rw [vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs]
  simp only [residueClass_one_eq]
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp

/-- Log-derivative bound near 1: -Re ζ'/ζ(σ) ≤ 1/(σ-1) + C for σ ∈ (1, 2]. -/
theorem neg_logDeriv_zeta_le :
    ∃ C : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C := by
  set g : ℝ → ℂ := fun σ => vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (σ : ℂ)
  have hg : ContinuousOn g (Set.Icc 1 2) := by
    apply (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp
      Complex.continuous_ofReal.continuousOn
    intro σ hσ
    simp only [Set.mem_setOf_eq, Complex.ofReal_re]
    exact hσ.1
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨C, fun σ h1 h2 => ?_⟩
  have hre : 1 < (σ : ℂ).re := by simpa using h1
  have he := aux_one_eq hre
  have hb := hC σ ⟨h1.le, h2⟩
  have hsplit : -deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)
      = g σ + 1 / ((σ : ℂ) - 1) := by
    simp only [g]; rw [he]; ring
  rw [hsplit, Complex.add_re]
  have h3 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [h3]
  have h4 : (g σ).re ≤ C := le_trans (Complex.re_le_norm _) hb
  linarith

#print axioms residueClass_one_eq
#print axioms aux_one_eq
#print axioms neg_logDeriv_zeta_le
