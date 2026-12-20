import Mathlib

theorem box910_poly (σ t x c sn : ℝ) (h1 : 9/10 ≤ σ) (h2 : σ ≤ 1) (h3 : 11/10 ≤ t) (h4 : t ≤ 6/5)
    (h5 : 1/2 ≤ x) (h6 : x ≤ 536/1000) (hc : 654/1000 ≤ c) (hs0 : 0 ≤ sn) (hs1 : sn ≤ 832/1000)
    (hcs : c ^ 2 + sn ^ 2 = 1) :
    (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 <
      (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 := by
  have hσ0 : 0 < σ := by linarith
  have ht2 : t^2 ≤ 36/25 := by nlinarith [mul_nonneg (sub_nonneg.2 h4) (by linarith : (0:ℝ) ≤ t + 6/5)]
  have ht1 : 121/100 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0:ℝ) ≤ t + 11/10)]
  have hs2 : (σ-1)^2 ≤ 1/100 := by nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
  have hs3 : 81/100 ≤ σ^2 := by nlinarith
  have hs4 : σ^2 ≤ 1 := by nlinarith
  have hR : (σ - 1 + x*c*(σ+1) + x*sn*t)^2 + (t + x*c*t - x*sn*(σ+1))^2 =
      (σ-1)^2+t^2 + x^2*((σ+1)^2+t^2) + 2*x*(c*(σ^2-1+t^2)) - 4*(x*sn*t) := by
    linear_combination (x^2*((σ+1)^2+t^2)) * hcs
  have a1 : 121/100 ≤ (σ-1)^2+t^2 := by have := sq_nonneg (σ-1); linarith
  have b1 : 1/4 * (482/100) ≤ x^2*((σ+1)^2+t^2) := by
    apply mul_le_mul (by nlinarith) (by nlinarith [sq_nonneg (σ+1)]) (by norm_num) (by positivity)
  have q1 : 102/100 ≤ σ^2-1+t^2 := by linarith
  have c1 : 654/1000 * (102/100) ≤ c*(σ^2-1+t^2) :=
    mul_le_mul hc q1 (by norm_num) (by linarith)
  have c2 : 1/2 * (654/1000 * (102/100)) ≤ x*(c*(σ^2-1+t^2)) :=
    mul_le_mul h5 c1 (by norm_num) (by linarith)
  have d1 : x*sn*t ≤ 536/1000*(832/1000)*(6/5) := by
    apply mul_le_mul (mul_le_mul h6 hs1 hs0 (by norm_num)) h4 (by linarith) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*x^2*(1/2+1/σ)^2/4 ≤
      (61/25)*(29/20)*(536/1000)^2*(1/2+1/(9/10))^2/4 := by
    have e1 : σ^2+t^2 ≤ 61/25 := by linarith
    have e2 : (σ-1)^2+t^2 ≤ 29/20 := by linarith
    have e3 : x^2 ≤ (536/1000)^2 := pow_le_pow_left₀ (by linarith) h6 2
    have e4 : 1/σ ≤ 1/(9/10) := one_div_le_one_div_of_le (by norm_num) h1
    have e5 : (1/2+1/σ)^2 ≤ (1/2+1/(9/10))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have p1 : 0 ≤ (σ-1)^2+t^2 := by positivity
    have p2 : 0 ≤ x^2 := by positivity
    have p3 : 0 ≤ (1/2+1/σ)^2 := by positivity
    have f1 := mul_le_mul e1 e2 p1 (by norm_num)
    have f2 := mul_le_mul f1 e3 p2 (by norm_num)
    have f3 := mul_le_mul f2 e5 p3 (by norm_num)
    linarith
  rw [hR]
  have : 2*x*(c*(σ^2-1+t^2)) = 2*(x*(c*(σ^2-1+t^2))) := by ring
  rw [this]
  norm_num at hL ⊢
  linarith

#print axioms box910_poly
