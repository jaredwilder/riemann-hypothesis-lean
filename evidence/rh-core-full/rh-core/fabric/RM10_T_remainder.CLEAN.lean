import Mathlib
namespace EM
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology


open Filter Topology

/-- T's remainder E: the weighted Euler–Maclaurin tail at w+1 is complex-differentiable on Re w > 0,
for any weights 0 ≤ A k ≤ K (k+1). -/
theorem RM10_T_remainder (A : ℕ → ℝ) (K : ℝ) (hA0 : ∀ k, 0 ≤ A k) (hAK : ∀ k, A k ≤ K * ((k:ℝ) + 1)) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1))
      {w : ℂ | 0 < w.re} := by
  intro z hz
  have hz0 : 0 < z.re := hz
  set δ := z.re / 2
  set R := ‖z‖ + 2
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < ‖z‖ + 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨by simp only [δ]; linarith, by linarith⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hK : 0 ≤ K := by
    have h := (hA0 0).trans (hAK 0); simp at h; exact h
  have hsum : Summable (fun k : ℕ => K * R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (fun w : ℂ => ∑' k : ℕ, ((A k : ℝ) : ℂ) * emD ((k:ℝ) + 1) (w + 1)) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs0 : s ≠ 0 := by
        intro e; have := hs.1; rw [e] at this; simp at this; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hpos1 : (0:ℝ) < (k:ℝ) + 1 + 1 := by positivity
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_mul
      unfold emD
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ ((differentiableAt_id.add (differentiableAt_const _)).sub
          (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub (differentiableAt_id.add (differentiableAt_const _))).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact ((differentiableAt_id.add (differentiableAt_const _)).neg).const_cpow
          (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1
      have hR : ‖s‖ < ‖z‖ + 1 := hs.2
      have hs0 : s ≠ 0 := by
        intro e; rw [e] at hsre; simp at hsre; linarith
      have hs1 : s + 1 ≠ 1 := by intro e; apply hs0; linear_combination e
      have hre1 : (s + 1).re = s.re + 1 := by simp
      have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
      have hb := emD_bound_pt ((k:ℝ) + 1) hpos (s + 1) (by rw [hre1]; linarith) hs1
      rw [hre1] at hb
      have hn1 : ‖s + 1‖ ≤ R := by
        calc ‖s + 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp only [R, norm_one]; linarith
      have hAn : ‖((A k : ℝ) : ℂ)‖ = A k := by rw [Complex.norm_real, Real.norm_of_nonneg (hA0 k)]
      have hpow : ((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) = ((k:ℝ) + 1) ^ (-(s.re + 1)) := by
        have := Real.rpow_add hpos 1 (-(s.re + 1 + 1))
        rw [Real.rpow_one] at this
        rw [← this]; congr 1; ring
      have e1 : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have hp : 0 ≤ ((k:ℝ) + 1) ^ (-(s.re + 1 + 1)) := by positivity
      have hR0 : 0 ≤ R := by simp only [R]; positivity
      rw [norm_mul, hAn]
      calc A k * ‖emD ((k:ℝ) + 1) (s + 1)‖
          ≤ (K * ((k:ℝ) + 1)) * (R * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by
            gcongr
            · exact hAK k
            · exact hb.trans (by gcongr)
        _ = K * R * (((k:ℝ) + 1) * ((k:ℝ) + 1) ^ (-(s.re + 1 + 1))) := by ring
        _ = K * R * ((k:ℝ) + 1) ^ (-(s.re + 1)) := by rw [hpow]
        _ ≤ K * R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
            have : 0 ≤ K * R := mul_nonneg hK hR0
            gcongr
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

end EM

#print axioms EM.RM10_T_remainder
