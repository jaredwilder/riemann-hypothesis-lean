import Mathlib

theorem box_poly (σ t x : ℝ) (h1 : 3/4 ≤ σ) (h2 : σ ≤ 1) (h3 : 1 ≤ t) (h4 : t ≤ 7/5)
    (h5 : 1/2 ≤ x) (h6 : x ≤ 3/5) :
    (σ^2+t^2)/4*x^2*(σ/2+1)^2*((σ-1)^2+t^2) <
      σ^2*((σ-1)^2+t^2 + x^2*((σ+1)^2+t^2) + 2*x*(13/25*(σ^2-1+t^2) - 9/5*t)) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6), mul_pos (by linarith : (0:ℝ) < σ) (by linarith : (0:ℝ) < x), sq_nonneg (σ - 1), sq_nonneg (t - 1), sq_nonneg (x - 1/2)]

#print axioms box_poly
