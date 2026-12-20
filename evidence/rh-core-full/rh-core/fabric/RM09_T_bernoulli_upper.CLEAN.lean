import Mathlib

set_option maxHeartbeats 800000

/-- The upper half of T's last estimate, whole: for x ≥ 2 and 0 ≤ θ ≤ 1,
x^θ - (x-1)^θ - θ x^(θ-1) ≤ θ (x-1)^(θ-1) / x  (= O(x^(θ-2))). -/
theorem RM09_T_bernoulli_upper (x θ : ℝ) (hx : 2 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ - (x - 1) ^ θ - θ * x ^ (θ - 1) ≤ θ * (x - 1) ^ (θ - 1) / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x - 1 := by linarith
  -- (a) Bernoulli at base x - 1 with s = 1/(x-1)
  have hs : (-1 : ℝ) ≤ 1 / (x - 1) := by
    have : 0 < 1 / (x - 1) := by positivity
    linarith
  have hb := rpow_one_add_le_one_add_mul_self hs hθ0 hθ1
  have hsplit : x = (x - 1) * (1 + 1 / (x - 1)) := by field_simp <;> ring
  have ha : x ^ θ ≤ (x - 1) ^ θ + θ * (x - 1) ^ (θ - 1) := by
    have hy : 0 ≤ (x - 1) ^ θ := Real.rpow_nonneg hy0.le θ
    calc x ^ θ = (x - 1) ^ θ * (1 + 1 / (x - 1)) ^ θ := by
            conv_lhs => rw [hsplit]
            rw [Real.mul_rpow hy0.le (by positivity)]
      _ ≤ (x - 1) ^ θ * (1 + θ * (1 / (x - 1))) := mul_le_mul_of_nonneg_left hb hy
      _ = (x - 1) ^ θ + θ * ((x - 1) ^ θ / (x - 1)) := by ring
      _ = (x - 1) ^ θ + θ * (x - 1) ^ (θ - 1) := by rw [Real.rpow_sub_one hy0.ne']
  -- (b) x^(θ-1) ≥ (x-1)^(θ-1) (x-1) / x, from x^θ ≥ (x-1)^θ
  have hmono : (x - 1) ^ θ ≤ x ^ θ := Real.rpow_le_rpow hy0.le (by linarith) hθ0
  have hbx : (x - 1) ^ (θ - 1) * (x - 1) / x ≤ x ^ (θ - 1) := by
    rw [Real.rpow_sub_one hy0.ne', Real.rpow_sub_one hx0.ne', div_mul_cancel₀ _ hy0.ne']
    exact div_le_div_of_nonneg_right hmono hx0.le
  have hθx : θ * ((x - 1) ^ (θ - 1) * (x - 1) / x) ≤ θ * x ^ (θ - 1) :=
    mul_le_mul_of_nonneg_left hbx hθ0
  have hkey : θ * (x - 1) ^ (θ - 1) - θ * ((x - 1) ^ (θ - 1) * (x - 1) / x)
      = θ * (x - 1) ^ (θ - 1) / x := by
    field_simp
    ring
  linarith [ha, hθx, hkey]

#print axioms RM09_T_bernoulli_upper
