import Mathlib

theorem lagarias_12 :
    ((∑ d ∈ (12:ℕ).divisors, d : ℕ) : ℝ) ≤
      (∑ k ∈ Finset.Icc (1:ℕ) 12, (1:ℝ)/(k:ℝ)) +
        Real.exp (∑ k ∈ Finset.Icc (1:ℕ) 12, (1:ℝ)/(k:ℝ)) * Real.log (∑ k ∈ Finset.Icc (1:ℕ) 12, (1:ℝ)/(k:ℝ)) := by
  have hs : (∑ d ∈ (12:ℕ).divisors, d : ℕ) = 28 := by decide
  have hH : (∑ k ∈ Finset.Icc (1:ℕ) 12, (1:ℝ)/(k:ℝ)) = 86021/27720 := by
    simp [Finset.sum_Icc_succ_top]
    norm_num
  rw [hs, hH]
  set H : ℝ := 86021/27720 with hHdef
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have hx : (0:ℝ) ≤ H - 3 := by norm_num [hHdef]
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hexp : Real.exp H = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (H - 3) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hHpos : (0:ℝ) < H := by norm_num [hHdef]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hHpos hepos)
  rw [Real.log_div hHpos.ne' hepos.ne', Real.log_exp] at hl
  have hlog : 2 - 2.7182818286 / H ≤ Real.log H := by
    have : (H / Real.exp 1)⁻¹ = Real.exp 1 / H := by rw [inv_div]
    rw [this] at hl
    have : Real.exp 1 / H ≤ 2.7182818286 / H := div_le_div_of_nonneg_right e2.le hHpos.le
    linarith
  have hA : (2.7182818283:ℝ)^3 * (1 + (H - 3) + (H - 3)^2/2) ≤ Real.exp H := by
    rw [hexp]
    have h3 : (2.7182818283:ℝ)^3 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      have := e1.le
      have h0 : (0:ℝ) ≤ 2.7182818283 := by norm_num
      calc (2.7182818283:ℝ)^3 = 2.7182818283 * 2.7182818283 * 2.7182818283 := by ring
        _ ≤ _ := by gcongr
    exact mul_le_mul h3 hq (by norm_num [hHdef]) (by positivity)
  have hb : (0:ℝ) ≤ 2 - 2.7182818286 / H := by norm_num [hHdef]
  have hAB := mul_le_mul hA hlog hb (Real.exp_pos _).le
  have : (28:ℝ) ≤ H + (2.7182818283:ℝ)^3 * (1 + (H - 3) + (H - 3)^2/2) * (2 - 2.7182818286 / H) := by
    norm_num [hHdef]
  push_cast
  linarith

#print axioms lagarias_12
