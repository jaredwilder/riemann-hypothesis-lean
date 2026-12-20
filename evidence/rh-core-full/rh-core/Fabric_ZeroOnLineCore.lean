import Mathlib

/-! THE CORE OF THE PER-ZERO CERTIFICATE (10-28 r9). If a region D holds AT MOST ONE zero of ζ (Jensen's job), is closed
under the mirror map s ↦ 1 − conj s (true for any disk centred on a point whose mirror is inside it), and every zero
in the strip has its mirror as a zero too (banked: strip_zero_reflect), then every zero of ζ in D lies ON the line. -/

theorem zero_on_line_of_unique
    (D : Set ℂ)
    (hmirrorD : ∀ s ∈ D, 1 - (starRingEnd ℂ) s ∈ D)
    (hmirrorZ : ∀ s ∈ D, riemannZeta s = 0 → riemannZeta (1 - (starRingEnd ℂ) s) = 0)
    (huniq : ∀ s₁ ∈ D, ∀ s₂ ∈ D, riemannZeta s₁ = 0 → riemannZeta s₂ = 0 → s₁ = s₂) :
    ∀ s ∈ D, riemannZeta s = 0 → s.re = 1 / 2 := by
  intro s hs hz
  have hm := huniq s hs _ (hmirrorD s hs) hz (hmirrorZ s hs hz)
  have hre := congrArg Complex.re hm
  simp [Complex.sub_re, Complex.conj_re] at hre
  linarith

#print axioms zero_on_line_of_unique
