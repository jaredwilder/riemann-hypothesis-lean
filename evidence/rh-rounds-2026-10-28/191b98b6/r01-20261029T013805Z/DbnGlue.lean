theorem dbn_glue (H : ℝ → ℂ → ℂ)
    (S1 : ∀ z : ℂ, H 0 z = 0 → |z.im| ≤ 1)
    (S2 : ∀ lam0 lam D : ℝ, lam0 ≤ lam → 0 ≤ D → (∀ z : ℂ, H lam0 z = 0 → |z.im| ≤ D) →
      ∀ z : ℂ, H lam z = 0 → z.im ^ 2 ≤ max (D ^ 2 - 2 * (lam - lam0)) 0) :
    ∀ lam : ℝ, (1:ℝ)/2 ≤ lam → ∀ z : ℂ, H lam z = 0 → z.im = 0 := by
  intro lam hl z hz
  have h := S2 0 lam 1 (by linarith) zero_le_one S1 z hz
  have hm : max ((1:ℝ) ^ 2 - 2 * (lam - 0)) 0 = 0 := max_eq_right (by nlinarith)
  rw [hm] at h
  nlinarith [sq_nonneg z.im]

theorem dbn_glue_ctrl (H : ℝ → ℂ → ℂ) :
    ∀ lam : ℝ, (1:ℝ)/2 ≤ lam → ∀ z : ℂ, H lam z = 0 → z.im = 0 := by
  intro lam hl z hz
  simp_all
