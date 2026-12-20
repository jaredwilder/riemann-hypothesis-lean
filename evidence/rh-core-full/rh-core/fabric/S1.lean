import Mathlib
open Complex

lemma kern_sub_one_bound (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ HurwitzZeta.evenKernel 0 t - 1 ∧
      HurwitzZeta.evenKernel 0 t - 1 ≤ 12 * Real.exp (-3 * t) := by
  have h := HurwitzZeta.hasSum_int_evenKernel₀ 0 (t := t) (by linarith)
  have h' : HasSum (fun n : ℤ => if n = 0 then (0:ℝ) else Real.exp (-Real.pi * (n:ℝ)^2 * t))
      (HurwitzZeta.evenKernel 0 t - 1) := by simpa using h
  have hnn : ∀ n : ℤ, 0 ≤ (if n = 0 then (0:ℝ) else Real.exp (-Real.pi * (n:ℝ)^2 * t)) := by
    intro n; split_ifs <;> positivity
  constructor
  · exact h'.nonneg hnn
  · set r : ℝ := Real.exp (-1) with hr
    set c : ℝ := 3 * Real.exp (-3 * t) with hc
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have he2 : (5/2:ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 2/5 := by
      rw [hr, Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hs : (1 - r)⁻¹ ≤ 5/3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hs0 : 0 < (1 - r)⁻¹ := inv_pos.2 (by linarith)
    have hc0 : 0 < c := by positivity
    have g1 := (hasSum_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left c
    have g2 := (hasSum_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left (c * r)
    have hH : HasSum (fun n : ℤ => c * r ^ n.natAbs) (c * (1 - r)⁻¹ + c * r * (1 - r)⁻¹) := by
      apply HasSum.of_nat_of_neg_add_one
      · simpa using g1
      · convert g2 using 1
        ext n
        have hn : (-((n:ℤ) + 1)).natAbs = n + 1 := by omega
        show c * r ^ (-((n:ℤ) + 1)).natAbs = c * r * r ^ n
        rw [hn, pow_succ]
        ring
    have hle : ∀ n : ℤ, (if n = 0 then (0:ℝ) else Real.exp (-Real.pi * (n:ℝ)^2 * t))
        ≤ c * r ^ n.natAbs := by
      intro n
      by_cases hn : n = 0
      · simp [hn]; positivity
      · rw [if_neg hn]
        have hm : (1:ℝ) ≤ |(n:ℝ)| := by
          have : (1:ℤ) ≤ |n| := Int.one_le_abs hn
          have : ((1:ℤ):ℝ) ≤ ((|n| : ℤ):ℝ) := by exact_mod_cast this
          simpa using this
        have hna : (n.natAbs : ℝ) = |(n:ℝ)| := by
          rw [Nat.cast_natAbs]; push_cast; rfl
        have hrp : r ^ n.natAbs = Real.exp (-(n.natAbs:ℝ)) := by
          rw [hr, ← Real.exp_nat_mul]; congr 1; ring
        rw [hrp, hc, hna]
        have h3 : Real.exp (-Real.pi * (n:ℝ)^2 * t) ≤ Real.exp 1 * Real.exp (-3*t) * Real.exp (-|(n:ℝ)|) := by
          rw [← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have hsq : (n:ℝ)^2 = |(n:ℝ)|^2 := (sq_abs _).symm
          rw [hsq]
          have hp := Real.pi_gt_three
          set m := |(n:ℝ)| with hmm
          nlinarith [mul_nonneg (sub_nonneg.2 ht) (by nlinarith : (0:ℝ) ≤ Real.pi * m^2 - 3),
            mul_nonneg (by linarith : (0:ℝ) ≤ Real.pi - 3) (by nlinarith : (0:ℝ) ≤ m^2 - 1)]
        calc _ ≤ _ := h3
          _ ≤ 3 * Real.exp (-3 * t) * Real.exp (-|(n:ℝ)|) := by
            have := Real.exp_pos (-3*t); have := Real.exp_pos (-|(n:ℝ)|)
            nlinarith [mul_pos ‹0 < Real.exp (-3*t)› ‹0 < Real.exp (-|(n:ℝ)|)›]
    have := hasSum_le hle h' hH
    have hE := Real.exp_pos (-3*t)
    have : c * (1 - r)⁻¹ + c * r * (1 - r)⁻¹ = c * (1 + r) * (1 - r)⁻¹ := by ring
    nlinarith [mul_pos hc0 hs0]

#print axioms kern_sub_one_bound
