import Mathlib

set_option maxHeartbeats 400000

/-- Half of T's last estimate, whole: for x ≥ 1 and 0 ≤ θ ≤ 1, (x - 1)^θ ≤ x^θ - θ x^(θ-1)
(Bernoulli for exponents in [0,1] at s = -1/x). -/
theorem RM08_T_bernoulli_lower (x θ : ℝ) (hx : 1 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (x - 1) ^ θ ≤ x ^ θ - θ * x ^ (θ - 1) := by
  have hx0 : 0 < x := by linarith
  have hs : (-1 : ℝ) ≤ -1 / x := by
    rw [neg_div, neg_le_neg_iff, div_le_one hx0]; exact hx
  have hb := rpow_one_add_le_one_add_mul_self hs hθ0 hθ1
  have hsplit : x - 1 = x * (1 + -1 / x) := by field_simp <;> ring
  have h1 : (0 : ℝ) ≤ 1 + -1 / x := by linarith
  rw [hsplit, Real.mul_rpow hx0.le h1]
  have hxt : 0 ≤ x ^ θ := Real.rpow_nonneg hx0.le θ
  calc x ^ θ * (1 + -1 / x) ^ θ ≤ x ^ θ * (1 + θ * (-1 / x)) := mul_le_mul_of_nonneg_left hb hxt
    _ = x ^ θ - θ * (x ^ θ / x) := by ring
    _ = x ^ θ - θ * x ^ (θ - 1) := by rw [Real.rpow_sub_one hx0.ne']

#print axioms RM08_T_bernoulli_lower
