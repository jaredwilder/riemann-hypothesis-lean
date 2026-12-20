import Mathlib

set_option autoImplicit false

theorem edge_one (b c : ℝ) (h1 : (1:ℝ)/2 ≤ c) (h2 : c ≤ b) :
    (∫ a in (1/2 : ℝ)..b, max (c - a) 0) = (c - 1/2)^2 / 2 := by
  have hcont : Continuous (fun a : ℝ => max (c - a) 0) :=
    (continuous_const.sub continuous_id).max continuous_const
  have hint1 : IntervalIntegrable (fun a : ℝ => max (c - a) 0) MeasureTheory.volume (1/2) c :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun a : ℝ => max (c - a) 0) MeasureTheory.volume c b :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have e1 : (∫ a in (1/2:ℝ)..c, max (c - a) 0) = ∫ a in (1/2:ℝ)..c, (c - a) := by
    refine intervalIntegral.integral_congr ?_
    intro a ha
    rw [Set.uIcc_of_le h1] at ha
    exact max_eq_left (by linarith [ha.2])
  have e2 : (∫ a in c..b, max (c - a) 0) = 0 := by
    have : (∫ a in c..b, max (c - a) 0) = ∫ a in c..b, (0:ℝ) := by
      refine intervalIntegral.integral_congr ?_
      intro a ha
      rw [Set.uIcc_of_le h2] at ha
      exact max_eq_right (by linarith [ha.1])
    rw [this]; simp
  rw [e1, e2, add_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
  ring

theorem msl_rh_edge_integral_sum_175 {I : Type*} (s : Finset I) (f : I → ℝ) (b : ℝ) (hb : ∀ i ∈ s, (1:ℝ)/2 ≤ f i ∧ f i ≤ b) : (∫ a in (1/2 : ℝ)..b, ∑ i ∈ s, max (f i - a) 0) = ∑ i ∈ s, (f i - 1/2)^2 / 2 := by
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    exact edge_one b (f i) (hb i hi).1 (hb i hi).2
  · intro i _
    exact ((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable _ _
