import Mathlib

set_option maxHeartbeats 1600000

/-- Half of T's last estimate, whole: for x ≥ 1 and 0 ≤ θ ≤ 1, (x - 1)^θ ≤ x^θ - θ x^(θ-1)
(Bernoulli for exponents in [0,1] at s = -1/x). -/
import Mathlib.Analysis.Complex.LocallyUniformLimit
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


/-- T's last lemma, whole: the leftover series Σ D(n+2) (n+2)^(-s), D(x) = x^θ - (x-1)^θ - θ x^(θ-1), is
differentiable on Re s > θ for 0 ≤ θ < 1 (terms dominated by θ (n+1)^(θ-2), summable). -/
theorem RM09_T_leftover_differentiable (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    DifferentiableOn ℂ
      (fun s : ℂ => ∑' n : ℕ,
        ((((n : ℝ) + 2) ^ θ - ((n : ℝ) + 2 - 1) ^ θ - θ * ((n : ℝ) + 2) ^ (θ - 1) : ℝ) : ℂ)
          * (((n + 2 : ℕ) : ℂ) ^ (-s)))
      {s : ℂ | θ < s.re} := by
  have hsum : Summable (fun n : ℕ => θ * ((n : ℝ) + 1) ^ (θ - 2)) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : θ - 2 < -1))
    refine (h.mul_left θ).congr (fun n => ?_)
    push_cast; ring_nf
  refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n => ?_)
    (isOpen_lt continuous_const Complex.continuous_re) (fun n s hs => ?_)
  · intro s _
    have hne : (((n + 2 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
    exact ((differentiableAt_const _).mul
      ((differentiableAt_id.neg).const_cpow (Or.inl hne))).differentiableWithinAt
  · simp only [Set.mem_setOf_eq] at hs
    have hx : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hlo := RM08_T_bernoulli_lower ((n : ℝ) + 2) θ (by linarith) hθ0 hθ1.le
    have hup := RM09_T_bernoulli_upper ((n : ℝ) + 2) θ hx hθ0 hθ1.le
    have hD0 : 0 ≤ ((n : ℝ) + 2) ^ θ - ((n : ℝ) + 2 - 1) ^ θ - θ * ((n : ℝ) + 2) ^ (θ - 1) := by linarith
    have hpos : 0 < n + 2 := by omega
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD0,
      Complex.norm_natCast_cpow_of_pos hpos]
    have hw : (((n + 2 : ℕ) : ℝ)) ^ ((-s).re) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · push_cast; linarith
      · simp only [Complex.neg_re]; linarith
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : θ * ((n : ℝ) + 2 - 1) ^ (θ - 1) / ((n : ℝ) + 2) ≤ θ * ((n : ℝ) + 1) ^ (θ - 2) := by
      rw [show (n : ℝ) + 2 - 1 = (n : ℝ) + 1 by ring]
      rw [show θ - 2 = (θ - 1) - 1 by ring, Real.rpow_sub_one hn1.ne', mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hθ0
      apply div_le_div_of_nonneg_left (Real.rpow_nonneg hn1.le _) hn1 (by linarith)
    calc (((n : ℝ) + 2) ^ θ - ((n : ℝ) + 2 - 1) ^ θ - θ * ((n : ℝ) + 2) ^ (θ - 1))
          * (((n + 2 : ℕ) : ℝ)) ^ ((-s).re)
        ≤ (((n : ℝ) + 2) ^ θ - ((n : ℝ) + 2 - 1) ^ θ - θ * ((n : ℝ) + 2) ^ (θ - 1)) * 1 :=
          mul_le_mul_of_nonneg_left hw hD0
      _ ≤ θ * ((n : ℝ) + 1) ^ (θ - 2) := by rw [mul_one]; linarith

#print axioms RM09_T_leftover_differentiable
