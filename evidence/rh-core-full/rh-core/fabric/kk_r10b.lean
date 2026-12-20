import Mathlib

theorem box_poly (σ t x : ℝ) (h1 : 3/4 ≤ σ) (h2 : σ ≤ 1) (h3 : 1 ≤ t) (h4 : t ≤ 7/5)
    (h5 : 1/2 ≤ x) (h6 : x ≤ 3/5) :
    (σ^2+t^2)/4*x^2*(σ/2+1)^2*((σ-1)^2+t^2) <
      σ^2*((σ-1)^2+t^2 + x^2*((σ+1)^2+t^2) + 2*x*(13/25*(σ^2-1+t^2) - 9/5*t)) := by
  have hσ0 : 0 < σ := by linarith
  have hx0 : 0 < x := by linarith
  have hL : (σ^2+t^2)/4*x^2*(σ/2+1)^2*((σ-1)^2+t^2) ≤ (1+t^2)/4*(9/25)*(9/4)*(1/16+t^2) := by
    have e1 : σ^2+t^2 ≤ 1+t^2 := by nlinarith
    have e2 : x^2 ≤ 9/25 := by nlinarith
    have e3 : (σ/2+1)^2 ≤ 9/4 := by nlinarith
    have e4 : (σ-1)^2+t^2 ≤ 1/16+t^2 := by nlinarith
    have p1 : 0 ≤ σ^2+t^2 := by positivity
    have p2 : 0 ≤ x^2 := by positivity
    have p3 : 0 ≤ (σ/2+1)^2 := by positivity
    have p4 : 0 ≤ (σ-1)^2+t^2 := by positivity
    calc (σ^2+t^2)/4*x^2*(σ/2+1)^2*((σ-1)^2+t^2) ≤ (1+t^2)/4*(9/25)*(9/4)*((σ-1)^2+t^2) := by gcongr
      _ ≤ _ := by gcongr
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6), mul_pos hσ0 hx0]

#print axioms box_poly
