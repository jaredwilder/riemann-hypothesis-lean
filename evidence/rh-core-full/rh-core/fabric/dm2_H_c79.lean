import Mathlib
open Complex

namespace EM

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

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith

noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith

set_option maxHeartbeats 4000000 in
theorem box2 (a b τ0 τ1 r0 r1 clo elo k Rlo : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr0' : r0 ≤ (2:ℝ)^(-b)) (hr1 : (2:ℝ)^(-a) ≤ r1)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (b+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (a-1) + (a+1)*r0*clo + r0*elo)
    (hnum : r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) < a^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : a ≤ σ) (h2 : σ ≤ b) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  unfold CN2 Rr Ii
  have hL0 : (693/1000:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 < 6932/10000 := by have := Real.log_two_lt_d9; linarith
  set L := Real.log 2 with hL
  set r : ℝ := (2:ℝ)^(-σ) with hr
  have hrlo : r0 ≤ r := le_trans hr0' (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hrhi : r ≤ r1 := le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hr1
  have hτpos : 0 ≤ τ := le_trans hτ0 h3
  set x := τ * L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ τ1 * (6932/10000) := by rw [hx]; nlinarith
  have hx1 : x ≤ 1 := by linarith
  -- cos bound
  have hc : clo ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hs1 : Real.sin x ≤ x := Real.sin_le hx0
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hs2 : x - x^3/4 ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h hx1).le
  -- e' = τ sin x lower bound
  have he : elo ≤ τ * Real.sin x := by
    have h5 : τ * (x - x^3/4) ≤ τ * Real.sin x := by gcongr
    have h6 : τ * (x - x^3/4) = τ^2 * L * (1 - x^2/4) := by rw [hx]; ring
    have h7 : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    have h8 : τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - x^2/4) := by
      have hpos : 0 ≤ 1 - (τ1*(6932/10000))^2/4 := by nlinarith
      have : 1 - (τ1*(6932/10000))^2/4 ≤ 1 - x^2/4 := by linarith
      calc τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - (τ1*(6932/10000))^2/4) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  have hR' : Rlo ≤ (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : (a+1)*r0*clo ≤ (σ+1)*r*Real.cos x := by
      calc (a+1)*r0*clo ≤ (σ+1)*r*clo := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hrlo hr0.le (by linarith)) hclo0
        _ ≤ (σ+1)*r*Real.cos x := mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) hrpos.le)
    have e2 : r0*elo ≤ r*(τ*Real.sin x) := mul_le_mul hrlo he helo0 hrpos.le
    have e3 : (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) = (σ-1) + (σ+1)*r*Real.cos x + r*(τ*Real.sin x) := by ring
    rw [e3]; linarith
  have hI' : τ0 * k ≤ τ + r*(τ*Real.cos x - (σ+1)*Real.sin x) := by
    have hrpos0 : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : r0*clo ≤ r*Real.cos x := mul_le_mul hrlo hc hclo0 hrpos0.le
    have hrpos : 0 < r := hrpos0
    have hs1' : 0 < σ + 1 := by linarith
    have e2 : (σ+1)*r*L ≤ (b+1)*r1*(6932/10000) := by
      have a1 : (σ+1)*r ≤ (b+1)*r1 := mul_le_mul (by linarith) hrhi hrpos.le (by linarith)
      have a2 : 0 ≤ (σ+1)*r := by positivity
      calc (σ+1)*r*L ≤ (σ+1)*r*(6932/10000) := mul_le_mul_of_nonneg_left hL1.le a2
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by norm_num)
    have e3 : τ * ((σ+1)*r*L) ≥ (σ+1)*r*Real.sin x := by
      have : (σ+1)*r*Real.sin x ≤ (σ+1)*r*x := mul_le_mul_of_nonneg_left hs1 (by positivity)
      have h9 : τ * ((σ+1)*r*L) = (σ+1)*r*x := by rw [hx]; ring
      linarith
    have e4 : τ * k ≤ τ * (1 + r*Real.cos x - (σ+1)*r*L) := by
      apply mul_le_mul_of_nonneg_left _ hτpos; linarith
    have e5 : τ0 * k ≤ τ * k := mul_le_mul_of_nonneg_right h3 hk0
    have e6 : τ * (1 + r*Real.cos x - (σ+1)*r*L) = τ + r*(τ*Real.cos x) - τ * ((σ+1)*r*L) := by ring
    have e7 : r*(τ*Real.cos x - (σ+1)*Real.sin x) = r*(τ*Real.cos x) - (σ+1)*r*Real.sin x := by ring
    rw [e7]; linarith
  have hRq : a * Rlo ≤ σ * ((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x)) := by
    exact mul_le_mul h1 hR' hR0 (by linarith)
  have hIq : a * (τ0*k) ≤ σ * (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x)) := by
    exact mul_le_mul h1 hI' (mul_nonneg hτ0 hk0) (by linarith)
  have hsq : a^2*(Rlo^2 + (τ0*k)^2) ≤ σ^2 * (((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x))^2 + (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x))^2) := by
    exact sqaux a σ _ _ Rlo (τ0*k) ha.le hRq hIq (mul_nonneg ha.le hR0) (mul_nonneg ha.le (mul_nonneg hτ0 hk0))
  have hlhs : (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have hr' : r^2 ≤ r1^2 := pow_le_pow_left₀ hrpos.le hrhi 2
    have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
    have hτ2 : τ^2 ≤ τ1^2 := pow_le_pow_left₀ hτpos h4 2
    have hs3 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : σ^2+τ^2 ≤ b^2+τ1^2 := by linarith
    have e2 : (σ-1)^2+τ^2 ≤ (1-a)^2+τ1^2 := by nlinarith
    have e0 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    have e00 : 0 ≤ σ^2+τ^2 := by positivity
    calc (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ ((b^2+τ1^2)*((1-a)^2+τ1^2))*r1^2 :=
          mul_le_mul (mul_le_mul e1 e2 e0 (by positivity)) hr' (by positivity) (by positivity)
      _ = _ := by ring
  linarith
theorem box2n (ka kb : ℕ) (τ0 τ1 r0 r1 clo elo k Rlo : ℝ)
    (ha : 0 < ka) (hab : ka ≤ kb) (hb : kb < 64)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (((kb:ℝ)/64)+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (((ka:ℝ)/64)-1) + (((ka:ℝ)/64)+1)*r0*clo + r0*elo)
    (hnum : r1^2*((((kb:ℝ)/64))^2+τ1^2)*((1-((ka:ℝ)/64))^2+τ1^2) < ((ka:ℝ)/64)^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  have hka : (0:ℝ) < ka := by exact_mod_cast ha
  have hkab : (ka:ℝ) ≤ kb := by exact_mod_cast hab
  have hkb : (kb:ℝ) < 64 := by exact_mod_cast hb
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  exact box2 ((ka:ℝ)/64) ((kb:ℝ)/64) τ0 τ1 r0 r1 clo elo k Rlo (by positivity) (by gcongr) (by rw [div_lt_one (by norm_num)]; exact hkb) hτ0 hτ hτ1 hr0 hlo hhi hclo hclo0 helo helo0 hk hk0 hR0 hR hnum σ τ h1 h2 h3 h4
theorem strip2_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 32 40 0 (27/200) (648417/1000000) (707109/1000000) (2489053/2500000) 0 (8490547/10000000) (936733/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b1 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 40 48 0 (27/200) (594601/1000000) (324211/500000) (2489053/2500000) 0 (4026983/5000000) (5869957/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 32 36 (27/200) (81/400) (5417/8000) (707109/1000000) (9901477/10000000) (125677/10000000) (9045663/10000000) (1028381/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b3 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 36 40 (27/200) (81/400) (648417/1000000) (67713/100000) (9901477/10000000) (125677/10000000) (1758551/2000000) (5738187/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 32 36 (81/400) (27/100) (5417/8000) (707109/1000000) (614053/625000) (70421/2500000) (359751/400000) (516971/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b5 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 36 40 (81/400) (27/100) (648417/1000000) (67713/100000) (614053/625000) (70421/2500000) (8743067/10000000) (1440427/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b6 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 40 48 (27/200) (27/100) (594601/1000000) (324211/500000) (614053/625000) (125193/10000000) (7975857/10000000) (5817469/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b7 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 32 36 (27/100) (27/80) (5417/8000) (707109/1000000) (389053/400000) (124571/2500000) (8927063/10000000) (5216307/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b8 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 36 40 (27/100) (27/80) (648417/1000000) (67713/100000) (389053/400000) (124571/2500000) (8679183/10000000) (5802337/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b9 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (297/800)) : CN2 σ τ :=
  box2n 32 36 (27/80) (297/800) (5417/8000) (707109/1000000) (9668853/10000000) (7763/100000) (8888147/10000000) (1069237/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b10 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (297/800) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 32 36 (297/800) (81/200) (5417/8000) (707109/1000000) (2401477/2500000) (936317/10000000) (4422763/5000000) (1347651/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b11 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 36 40 (27/80) (81/200) (648417/1000000) (67713/100000) (2401477/2500000) (96727/1250000) (8601103/10000000) (1464749/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b12 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 40 48 (27/100) (81/200) (594601/1000000) (324211/500000) (2401477/2500000) (247621/5000000) (313827/400000) (1165191/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b13 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 32 34 (81/200) (351/800) (43247/62500) (707109/1000000) (9537489/10000000) (555203/5000000) (9093787/10000000) (2833787/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b14 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 34 36 (81/200) (351/800) (5417/8000) (691957/1000000) (9537489/10000000) (555203/5000000) (560207/625000) (2976653/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b15 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 32 34 (351/800) (189/400) (43247/62500) (707109/1000000) (9463597/10000000) (81141/625000) (4521329/5000000) (5720863/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b16 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 34 36 (351/800) (189/400) (5417/8000) (691957/1000000) (9463597/10000000) (81141/625000) (4456639/5000000) (6003889/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b17 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 36 40 (81/200) (189/400) (648417/1000000) (67713/100000) (9463597/10000000) (553103/5000000) (4254413/5000000) (296517/500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b18 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (783/1600)) : CN2 σ τ :=
  box2n 32 34 (189/400) (783/1600) (43247/62500) (707109/1000000) (4712299/5000000) (1502653/10000000) (1126959/1250000) (5821817/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b19 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 32 33 (783/1600) (81/160) (699487/1000000) (707109/1000000) (9384231/10000000) (1608553/10000000) (9135039/10000000) (5971383/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b20 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 33 34 (783/1600) (81/160) (43247/62500) (174873/250000) (9384231/10000000) (1608553/10000000) (566787/625000) (6110907/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b21 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 34 36 (189/400) (81/160) (5417/8000) (691957/1000000) (9384231/10000000) (1499531/10000000) (4429769/5000000) (6057887/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b22 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 32 33 (81/160) (837/1600) (699487/1000000) (707109/1000000) (291953/312500) (858847/5000000) (4552923/5000000) (187623/312500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b23 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 33 34 (81/160) (837/1600) (43247/62500) (174873/250000) (291953/312500) (858847/5000000) (9039713/10000000) (3071329/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b24 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (1701/3200)) : CN2 σ τ :=
  box2n 32 33 (837/1600) (1701/3200) (699487/1000000) (707109/1000000) (1864223/2000000) (229011/1250000) (909089/1000000) (6061519/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b25 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1701/3200) ≤ τ) (h4 : τ ≤ (3429/6400)) : CN2 σ τ :=
  box2n 32 33 (1701/3200) (3429/6400) (699487/1000000) (707109/1000000) (1163787/1250000) (378121/2000000) (4541661/5000000) (60911/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b26 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3429/6400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 32 33 (3429/6400) (27/50) (699487/1000000) (707109/1000000) (145303/156250) (1919649/10000000) (1815139/2000000) (243999/400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b27 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 33 34 (837/1600) (27/50) (43247/62500) (174873/250000) (145303/156250) (457507/2500000) (9009887/10000000) (6175183/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b28 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 34 36 (81/160) (27/50) (5417/8000) (691957/1000000) (145303/156250) (856933/5000000) (8802091/10000000) (3057527/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b29 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 36 40 (189/400) (27/50) (648417/1000000) (67713/100000) (145303/156250) (186621/1250000) (525147/625000) (6014759/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b30 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 40 48 (81/200) (27/50) (594601/1000000) (324211/500000) (145303/156250) (548437/5000000) (383171/500000) (2943761/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

set_option maxHeartbeats 8000000 in
theorem strip2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ := by
  rcases le_total τ (27/100) with hh | hh
  · 
    rcases le_total τ (27/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        exact strip2_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (81/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total τ (81/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (27/80) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (297/800) with hh | hh
            · 
              exact strip2_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact strip2_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (189/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (351/800) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (81/160) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (783/1600) with hh | hh
                · 
                  exact strip2_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (837/1600) with hh | hh
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    rcases le_total τ (1701/3200) with hh | hh
                    · 
                      exact strip2_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total τ (3429/6400) with hh | hh
                      · 
                        exact strip2_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact strip2_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)

theorem zeta_ne_zero_low2 (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re < 1) (h3 : |s.im| ≤ 27/50) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  by_cases hs : s.re ≤ 3/4
  · exact zeta_ne_zero_N2 s h0 hs1 (CN2_of_abs _ _ (strip2 s.re |s.im| h1 hs (abs_nonneg _) h3))
  · push_neg at hs
    apply zeta_ne_zero_parabola s (by linarith) h2
    have h5 : s.im^2 ≤ (27/50)^2 := by
      rw [← sq_abs s.im]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith

end EM

#print axioms EM.zeta_ne_zero_low2

namespace EM

noncomputable def emQ (x : ℝ) : ℝ := (x ^ 2 - x + 1 / 6) / 2

noncomputable def emR (a : ℝ) (s : ℂ) : ℂ :=
  emD a s - ((((a:ℝ):ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / 2)
    - s / 12 * ((((a + 1 : ℝ)) : ℂ) ^ (-s - 1) - ((a:ℝ):ℂ) ^ (-s - 1))

theorem emR_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emR a s = s * (s + 1) * ∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set G : ℝ → ℂ := fun u => (u : ℂ) ^ (1 - s) / (1 - s) - (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s)
      - s * ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) + (u : ℂ) ^ (-s) / 2 with hG
  have hF : ∀ x ∈ Set.uIcc a (a+1),
      HasDerivAt G (s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have dq : HasDerivAt (fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ)) ((((x - a) - 1/2 : ℝ)) : ℂ) x := by
      have h : HasDerivAt (fun u : ℝ => emQ (u - a)) ((x - a) - 1/2) x := by
        have h0 := (((hasDerivAt_id x).sub_const a).pow 2).sub ((hasDerivAt_id x).sub_const a)
        have h1 := (h0.add_const (1/6)).div_const 2
        convert h1 using 1
        simp; ring
      exact h.ofReal_comp
    have := (((d2.div_const (1 - s)).sub (d0.mul d1)).sub ((dq.const_mul s).mul d3)).add (d1.div_const 2)
    convert this using 1
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (-s - 1 - 1) = -s - 2 := by ring
    simp only [e1, e2]
    rw [mul_div_cancel_left₀ _ h1s]
    push_cast
    ring
  have hcont : ContinuousOn
      (fun x : ℝ => s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul
    · unfold emQ; fun_prop
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  simp only [hG, emR, emD, emQ]
  rw [show (s - 1) = -(1 - s) by ring]
  push_cast
  field_simp
  ring

theorem emR_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emR a s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
  rw [emR_integral a ha s hs, norm_mul, norm_mul]
  have hq : ∀ u ∈ Set.Icc a (a+1),
      ‖((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤ (1/12) * u ^ (-(s.re + 2)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real]
    have : (-s - 2).re = -(s.re + 2) := by simp; ring
    rw [this]
    have hp : 0 ≤ u ^ (-(s.re + 2)) := by positivity
    have hQ : ‖emQ (u - a)‖ ≤ 1/12 := by
      rw [Real.norm_eq_abs, abs_le]; unfold emQ
      constructor <;> nlinarith [sq_nonneg (u - a - 1/2), mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hu.2)]
    exact mul_le_mul_of_nonneg_right hQ hp
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => (1/12) * u ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => hq u ⟨hu.1.le, hu.2⟩)) ?_
  · have hI : ∫ u in a..(a+1), (1/12:ℝ) * u ^ (-(s.re + 2))
        = (1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
      have : -(s.re + 2) + 1 = -(s.re + 1) := by ring
      rw [this]
      have : s.re + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hI] at hle
    calc ‖s‖ * ‖s + 1‖ * ‖∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ ‖s‖ * ‖s + 1‖ * ((1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1))) := by
          gcongr
      _ = _ := by ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt

open Filter Topology

theorem emR_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 / (s.re + 1) *
      (((N:ℝ) + k) ^ (-(s.re + 1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(s.re + 1))) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emR_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  ring

theorem emRTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emR ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN (s.re + 1) (by linarith)).1.mul_left
    (‖s‖ * ‖s + 1‖ / 12 / (s.re + 1))) (emR_shift_bound N hN s hs0 hs)

/-- order-2 remainder tail bound. -/
theorem emRTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  have ht := tele_real N hN (s.re + 1) (by linarith)
  refine (norm_tsum_le_tsum_norm (emRTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emR_shift_bound N hN s hs0 hs) (emRTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2, show -s.re - 1 = -(s.re + 1) by ring, mul_comm 12, ← div_div]
  ring

theorem emTail_split (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = (N:ℂ) ^ (-s) / 2 - s / 12 * (N:ℂ) ^ (-s - 1) + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set h : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) with hh
  set h1 : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) with hh1
  set f : ℕ → ℂ := fun k => h k / 2 - s / 12 * h1 k with hf
  have hA : ∀ k : ℕ, emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s = f k - f (k+1) := by
    intro k
    simp only [emR, hf, hh, hh1]
    push_cast
    ring_nf
  have hS : Summable (fun k => f k - f (k+1)) :=
    ((emTail_summable N hN s hs0 hs).sub (emRTail_summable N hN s hs0 hs)).congr hA
  have hnorm : ∀ (c : ℂ) (σ : ℝ), c.re = -σ → ∀ k : ℕ,
      ‖((((N:ℝ) + k : ℝ)) : ℂ) ^ c‖ = ((N:ℝ) + k) ^ (-σ) := by
    intro c σ hc k
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hc]
  have t1 : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh, hnorm (-s) s.re (by rw [Complex.neg_re])]
    exact rpow_tend_zero N hN s.re hs0
  have t2 : Tendsto h1 atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh1, hnorm (-s - 1) (s.re + 1) (by rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring)]
    exact rpow_tend_zero N hN (s.re + 1) (by linarith)
  have tf : Tendsto f atTop (𝓝 0) := by
    have := (t1.div_const 2).sub (t2.const_mul (s / 12))
    simpa [hf] using this
  have hT := tele_tsum f 0 hS tf
  have hsplit : emTail N s = (∑' k : ℕ, (emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s))
      + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
    unfold emTail
    rw [(emTail_summable N hN s hs0 hs).tsum_sub (emRTail_summable N hN s hs0 hs)]
    ring
  rw [hsplit, tsum_congr hA, hT]
  simp only [hf, hh, hh1, Nat.cast_zero, add_zero, sub_zero, Complex.ofReal_natCast]

/-- ORDER-2 EULER-MACLAURIN for zeta on Re s > 0, s ≠ 1. -/
theorem zeta_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12)‖
      ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [zeta_euler_maclaurin N hN s h0 h1]
  have := emTail_split N hN s h0 h1
  unfold emTail at this
  rw [this]
  have e : ∀ (x y z w r : ℂ), x + y - (z / 2 - s / 12 * w + r) - (x + y - z / 2 + s * w / 12) = -r := by
    intros; ring
  rw [e, norm_neg]
  exact emRTail_bound N hN s h0 h1

end EM

#print axioms EM.zeta_em2

namespace EM

theorem zeta_ne_zero_of_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hB : ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := zeta_em2 N hN s h0 h1
  rw [hz, zero_sub, norm_neg] at h
  linarith

end EM


namespace EM
namespace RB2_T0

theorem nb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : z.re * z.re + z.im * z.im ≤ c ^ 2) : ‖z‖ ≤ c := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem nlb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : c ^ 2 ≤ z.re * z.re + z.im * z.im) : c ≤ ‖z‖ := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem rp_half : (2:ℝ) ^ (-(1/2:ℝ)) ≤ 7072/10000 := by
  have hp : 0 < (2:ℝ) ^ (-(1/2:ℝ)) := by positivity
  have hx : ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith

theorem tile (s : ℂ) : 1/2 ≤ s.re → s.re ≤ 129/256 → 2 ≤ s.im → s.im ≤ 2 + 1/64 → riemannZeta s ≠ 0 := by
  intro h1 h2 h3 h4
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at h3; simp at h3; linarith
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply zeta_ne_zero_of_em2 2 (by norm_num) s h0 hs1
  simp only [Nat.cast_ofNat]
  -- algebra: B = 1 + w * g
  set w : ℂ := (2:ℂ) ^ (-s) with hw
  have e1 : (2:ℂ) ^ (1 - s) = 2 * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have e2 : (2:ℂ) ^ (-s - 1) = w / 2 := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_neg_one]; ring
  have e3 : 1 / (2:ℂ) ^ s = w := by rw [hw, Complex.cpow_neg, one_div]
  have hB : (∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + (2 : ℂ) ^ (1 - s) / (s - 1)
        - (2:ℂ) ^ (-s) / 2 + s * (2:ℂ) ^ (-s - 1) / 12) = 1 + w * ((s + 3) / (2 * (s - 1)) + s / 24) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, e1, e2, ← hw]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, Complex.one_cpow, one_add_one_eq_two, e3]
    field_simp
    ring
  rw [hB]
  -- numeric have-chain
  have hn1 : ‖s‖ ≤ 208/100 := nb s _ (by norm_num) (by nlinarith)
  have hn2 : ‖s + 1‖ ≤ 252/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn3 : ‖s + 3‖ ≤ 405/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn4 : 206/100 ≤ ‖s - 1‖ := nlb _ _ (by norm_num) (by simp; nlinarith)
  have hpw : (2:ℝ) ^ (-s.re) ≤ 7072/10000 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rp_half
  have hwn : ‖w‖ ≤ 7072/10000 := by
    rw [hw, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simpa using hpw
  have hR : (2:ℝ) ^ (-s.re - 1) ≤ 3536/10000 := by
    rw [show -s.re - 1 = -s.re + -1 by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]
    linarith
  have hg1 : ‖(s + 3) / (2 * (s - 1))‖ ≤ 405/412 := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hg2 : ‖s / 24‖ ≤ 208/2400 := by
    rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  have hg : ‖(s + 3) / (2 * (s - 1)) + s / 24‖ ≤ 405/412 + 208/2400 :=
    le_trans (norm_add_le _ _) (by linarith)
  have hwg : ‖w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ ≤ 7072/10000 * (405/412 + 208/2400) := by
    rw [norm_mul]; exact mul_le_mul hwn hg (norm_nonneg _) (by norm_num)
  have hlo : 1 - 7072/10000 * (405/412 + 208/2400) ≤ ‖1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ := by
    have := norm_sub_le (1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)) (w * ((s + 3) / (2 * (s - 1)) + s / 24))
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have hhi : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) ≤ 208/100 * (252/100) * (3536/10000) / 18 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have a : ‖s‖ * ‖s + 1‖ ≤ 208/100 * (252/100) := mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
    have b : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) ≤ 208/100 * (252/100) * (3536/10000) :=
      mul_le_mul a hR (by positivity) (by norm_num)
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s+1))) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-s.re - 1))]
  linarith

end RB2_T0
end EM

#print axioms EM.RB2_T0.tile

namespace EM

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t

theorem ncpow_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨rr n s.re s.im, -ii n s.re s.im⟩ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg hn'.le
  unfold rr ii
  rw [Real.rpow_def_of_pos hn']
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

theorem term_re (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).re = rr (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem term_im (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).im = -ii (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

/-! ## ORDER-2 DMSL machinery. Convention: (N:ℂ)^(-s) = ⟨rr N σ t, -ii N σ t⟩ (ncpow_eq). -/

noncomputable def PRe2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PRe N σ t - ((σ-1) * rr N σ t + t * ii N σ t) / 2
    + (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t) / (12 * (N:ℝ))
noncomputable def PIm2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PIm N σ t - (t * rr N σ t - (σ-1) * ii N σ t) / 2
    + ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t) / (12 * (N:ℝ))

theorem bridge2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12) = ⟨PRe2 N s.re s.im, PIm2 N s.re s.im⟩ := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set w : ℂ := (N:ℂ)^(-s) with hwdef
  have e1 : (N : ℂ) ^ (1 - s) = N * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hNe, Complex.cpow_one]
  have e2 : (N : ℂ) ^ (-s - 1) = w / N := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ hNe, Complex.cpow_neg_one]; ring
  have hX : (s - 1) * (S + (N : ℂ) ^ (1 - s) / (s - 1) - w / 2 + s * (N:ℂ) ^ (-s - 1) / 12)
      = (s-1) * S + N * w - ((s-1) * w) * (((1/2:ℝ)):ℂ) + ((s-1) * s * w) * (((1/(12*(N:ℝ)):ℝ)):ℂ) := by
    rw [e1, e2]; push_cast; field_simp; try ring
  rw [hX]
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw : w = ⟨rr N s.re s.im, -ii N s.re s.im⟩ := ncpow_eq N hN0 s
  rw [hw]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PRe2 PRe
    ring
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PIm2 PIm
    ring

end EM

#print axioms EM.bridge2

namespace EM

set_option maxHeartbeats 1000000 in
theorem crit2_of_bounds (N : ℕ) (σ t a b t1 q1 dR dI : ℝ) (hN : 1 ≤ N) (ha : 0 < a) (h1 : a ≤ σ)
    (h2 : σ ≤ b) (hb : b ≤ 1) (ht : 0 < t) (ht1 : t ≤ t1) (hq : (N:ℝ)^(-σ) ≤ q1)
    (hR : dR^2 ≤ PRe2 N σ t ^ 2) (hI : dI^2 ≤ PIm2 N σ t ^ 2)
    (hnum : (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2)
      < (12*(a+1))^2 * (dR^2 + dI^2)) :
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  set s : ℂ := (σ:ℂ) + (t:ℂ) * Complex.I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [him] at this; simp at this; linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply zeta_ne_zero_of_em2 N hN s (by rw [hre]; linarith) hs1
  have hb2 := bridge2 N hN s hs1
  rw [hre, him] at hb2
  set B : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12 with hB
  have hP2 : (‖s - 1‖ * ‖B‖)^2 = PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2 := by
    rw [← norm_mul, hb2, Complex.sq_norm, Complex.normSq_apply]; ring
  have hs2 : ‖s‖^2 = σ^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hs3 : ‖s + 1‖^2 = (σ+1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hs4 : ‖s - 1‖^2 = (σ-1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs1)
  rw [hre, Real.rpow_sub_one hN0.ne' (-σ)]
  set L : ℝ := ‖s‖ * ‖s + 1‖ * ((N:ℝ) ^ (-σ) / N) with hL
  rw [div_lt_iff₀ (by linarith)]
  have hpos : 0 ≤ ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (by linarith)) (norm_nonneg _)
  suffices hk : L * ‖s - 1‖ < ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ from lt_of_mul_lt_mul_right hk hu.le
  apply lt_of_pow_lt_pow_left₀ 2 hpos
  have hLs : (L * ‖s - 1‖)^2 = (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2 := by
    rw [hL, mul_pow, mul_pow, mul_pow, hs2, hs3, hs4]; ring
  have hRs : (‖B‖ * (12 * (σ + 1)) * ‖s - 1‖)^2 = (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) := by
    rw [← hP2]; ring
  rw [hLs, hRs]
  have hr0 : 0 ≤ (N:ℝ)^(-σ) / N := by positivity
  have hqq : ((N:ℝ)^(-σ) / N)^2 ≤ (q1/N)^2 :=
    pow_le_pow_left₀ hr0 (div_le_div_of_nonneg_right hq hN0.le) 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hσ3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht.le ht1 2
  have hs5 : (σ-1)^2 ≤ (1-a)^2 := by
    have e : (1-a)^2 - (σ-1)^2 = (σ-a)*(2-a-σ) := by ring
    have := mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)
    linarith
  have hA : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2)
      ≤ (b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      (by linarith) (by positivity) (by positivity)
  have hLL : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2
      ≤ (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2) := by
    calc _ ≤ ((b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2)) * (q1/N)^2 :=
          mul_le_mul hA hqq (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : (12*(a+1))^2 ≤ (12*(σ+1))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hRR : (12*(a+1))^2 * (dR^2 + dI^2) ≤ (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

end EM

#print axioms EM.crit2_of_bounds

namespace EM

/-! ## DMSL rh_boxes ORDER-2 interval machinery (oracle/dmsl/rh_boxes.py) -/

theorem iadd (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a + c ∧ b + d ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨by linarith [hx.1, hy.1, h.1], by linarith [hx.2, hy.2, h.2]⟩
theorem isub (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a - d ∧ b - c ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨by linarith [hx.1, hy.2, h.1], by linarith [hx.2, hy.1, h.2]⟩
theorem icmul (lo hi c : ℝ) (hc : 0 ≤ c) {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (h : lo ≤ c * a ∧ c * b ≤ hi) : lo ≤ c * x ∧ c * x ≤ hi :=
  ⟨le_trans h.1 (mul_le_mul_of_nonneg_left hx.1 hc), le_trans (mul_le_mul_of_nonneg_left hx.2 hc) h.2⟩
theorem imul_nn (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ 0 ≤ c ∧ lo ≤ a * c ∧ b * d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · exact le_trans h2 (mul_le_mul hx.1 hy.1 h1 (by linarith [hx.1]))
  · exact le_trans (mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by linarith [hx.1, hx.2])) h3
theorem imul_px (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ lo ≤ a*c ∧ lo ≤ b*c ∧ a*d ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : 0 ≤ x := le_trans h0 hx1
  have e1 : x*c ≤ x*y := mul_le_mul_of_nonneg_left hy1 hx0
  have e2 : x*y ≤ x*d := mul_le_mul_of_nonneg_left hy2 hx0
  constructor
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx1 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hc; linarith
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx2 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hd; linarith
theorem imul_py (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ c ∧ lo ≤ a*c ∧ lo ≤ a*d ∧ b*c ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hy0 : 0 ≤ y := le_trans h0 hy1
  have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
  have e2 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
  constructor
  · rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
    · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
  · rcases le_total 0 b with hb | hb
    · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
    · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
theorem imul_nx (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : b ≤ 0 ∧ lo ≤ a*d ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ b*c ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : x ≤ 0 := le_trans hx2 h0
  have e1 : x*d ≤ x*y := mul_le_mul_of_nonpos_left hy2 hx0
  have e2 : x*y ≤ x*c := mul_le_mul_of_nonpos_left hy1 hx0
  constructor
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx1 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hd; linarith
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx2 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hc; linarith
theorem imul (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a*c ∧ lo ≤ a*d ∧ lo ≤ b*c ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ a*d ≤ hi ∧ b*c ≤ hi ∧ b*d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
    · have e1 : b*y ≤ x*y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy1 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy2 hb; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
    · have e1 : x*y ≤ a*y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy2 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy1 ha; linarith

theorem SR_one (σ t : ℝ) : SR 1 σ t = 1 := by simp [SR, rr]
theorem SI_one (σ t : ℝ) : SI 1 σ t = 0 := by simp [SI, ii]
theorem SR_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SR n σ t ∧ SR n σ t ≤ hi1)
    (hr : lo2 ≤ rr (n+1) σ t ∧ rr (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SR (n+1) σ t ∧ SR (n+1) σ t ≤ hi := by
  have e : SR (n+1) σ t = SR n σ t + rr (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc
theorem SI_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SI n σ t ∧ SI n σ t ≤ hi1)
    (hr : lo2 ≤ ii (n+1) σ t ∧ ii (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SI (n+1) σ t ∧ SI (n+1) σ t ≤ hi := by
  have e : SI (n+1) σ t = SI n σ t + ii (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc

theorem rpow_key (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
  have hn0 : (0:ℝ) < n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
  rw [this, Real.rpow_neg hn0.le, Real.rpow_natCast]; simp

theorem rpow_lo (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (kb m : ℕ) (q0 : ℝ) (hm : 0 < m)
    (hb : b = (kb:ℝ)/m) (hq0 : 0 ≤ q0) (h0 : q0^m * (n:ℝ)^kb ≤ 1) : q0 ≤ (n:ℝ)^(-b) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^kb := by positivity
  rw [hb]
  have hp : 0 ≤ (n:ℝ)^(-((kb:ℝ)/m)) := by positivity
  by_contra hc
  have hc' : (n:ℝ)^(-((kb:ℝ)/m)) < q0 := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hp (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm kb] at this
  have h3 : q0^m ≤ 1 / (n:ℝ)^kb := by rw [le_div_iff₀ hpk]; exact h0
  linarith

theorem rpow_hi (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ka m : ℕ) (q1 : ℝ) (hm : 0 < m)
    (ha : a = (ka:ℝ)/m) (hq1 : 0 ≤ q1) (h1 : 1 ≤ q1^m * (n:ℝ)^ka) : (n:ℝ)^(-a) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^ka := by positivity
  rw [ha]
  by_contra hc
  have hc' : q1 < (n:ℝ)^(-((ka:ℝ)/m)) := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hq1 (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm ka] at this
  have h3 : 1 / (n:ℝ)^ka ≤ q1^m := by rw [div_le_iff₀ hpk]; linarith
  linarith

theorem rpow_mid (n : ℕ) (hn : 1 ≤ n) {σ a b q0 q1 : ℝ} (hlo : q0 ≤ (n:ℝ)^(-b)) (hhi : (n:ℝ)^(-a) ≤ q1)
    (h1 : a ≤ σ) (h2 : σ ≤ b) : q0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)),
    le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi⟩

theorem log_next (k : ℕ) (hk : 1 ≤ k) (K : ℕ) (lo hi lo' hi' : ℝ)
    (h1 : lo ≤ Real.log (k:ℝ)) (h2 : Real.log (k:ℝ) ≤ hi)
    (h3 : lo' ≤ lo + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      - (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)))
    (h4 : hi + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      + (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)) ≤ hi') :
    lo' ≤ Real.log ((k+1:ℕ):ℝ) ∧ Real.log ((k+1:ℕ):ℝ) ≤ hi' := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) + 1 ≠ 0 := by positivity
  set x : ℝ := 1/((k:ℝ)+1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1) K
  rw [abs_of_pos hx0] at hb
  have hl : Real.log (1 - x) = Real.log (k:ℝ) - Real.log ((k+1:ℕ):ℝ) := by
    have e : 1 - x = (k:ℝ) / ((k+1:ℕ):ℝ) := by
      rw [hx]; push_cast; field_simp <;> ring
    have hkp : (0:ℝ) < ((k+1:ℕ):ℝ) := by push_cast; linarith
    rw [e, Real.log_div (ne_of_gt (by linarith)) hkp.ne']
  rw [hl] at hb
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

noncomputable def Cp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j) / ((2*j).factorial : ℝ)
noncomputable def Sp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j+1) / ((2*j+1).factorial : ℝ)

theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (2*n), f m = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem pI_pow_even (p : ℝ) (j : ℕ) : ((p:ℂ)*Complex.I)^(2*j) = (((-1:ℝ)^j * p^(2*j) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring

theorem cs_taylor (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 20) :
    |Real.cos p - Cp p| ≤ p^40 / (Nat.factorial 40) * 2 ∧
    |Real.sin p - Sp p| ≤ p^40 / (Nat.factorial 40) * 2 := by
  have hn : ‖(p:ℂ)*Complex.I‖ = p := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hp0]
  have hb := Complex.exp_bound' (x := (p:ℂ) * Complex.I) (n := 40) (by rw [hn]; norm_num; linarith)
  rw [hn] at hb
  have hs : ∑ m ∈ Finset.range 40, ((p:ℂ)*Complex.I)^m / (m.factorial : ℂ)
      = ((Cp p : ℝ) : ℂ) + ((Sp p : ℝ) : ℂ) * Complex.I := by
    rw [show (40:ℕ) = 2*20 from rfl, sum_even_odd]
    unfold Cp Sp
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, pI_pow_even]
    push_cast
    ring
  have he : Complex.exp ((p:ℂ)*Complex.I) = ((Real.cos p : ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hs, he] at hb
  have hre : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).re
      = Real.cos p - Cp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).im
      = Real.sin p - Sp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  constructor
  · rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hb
  · rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hb

theorem cs_pt (p cl ch sl sh : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 20)
    (h : cl ≤ Cp p - p^40 / (Nat.factorial 40) * 2 ∧ Cp p + p^40 / (Nat.factorial 40) * 2 ≤ ch ∧
         sl ≤ Sp p - p^40 / (Nat.factorial 40) * 2 ∧ Sp p + p^40 / (Nat.factorial 40) * 2 ≤ sh) :
    (cl ≤ Real.cos p ∧ Real.cos p ≤ ch) ∧ (sl ≤ Real.sin p ∧ Real.sin p ≤ sh) := by
  obtain ⟨hc, hs⟩ := cs_taylor p h0 h1
  obtain ⟨a1, a2, a3, a4⟩ := h
  have c := abs_le.1 hc
  have s := abs_le.1 hs
  exact ⟨⟨by linarith [c.1], by linarith [c.2]⟩, by linarith [s.1], by linarith [s.2]⟩

theorem dtrig (x c w : ℝ) {lo hi : ℝ} (hw : 0 ≤ w ∧ w ≤ 1 ∧ c - w ≤ lo ∧ hi ≤ c + w)
    (hx : lo ≤ x ∧ x ≤ hi) :
    (1 - w^2/2 ≤ Real.cos (x - c) ∧ Real.cos (x - c) ≤ 1) ∧ (-w ≤ Real.sin (x - c) ∧ Real.sin (x - c) ≤ w) := by
  obtain ⟨hw0, hw1, hl, hh⟩ := hw
  have hp := Real.pi_gt_three
  have d1 : -w ≤ x - c := by linarith [hx.1]
  have d2 : x - c ≤ w := by linarith [hx.2]
  have hsq : (x - c)^2 ≤ w^2 := by nlinarith
  refine ⟨⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := x - c)], Real.cos_le_one _⟩, ?_⟩
  rcases le_total 0 (x - c) with h | h
  · have := Real.sin_le h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    constructor <;> linarith
  · have e1 := Real.sin_le (show 0 ≤ -(x - c) by linarith)
    have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(x - c) by linarith) (by linarith)
    rw [Real.sin_neg] at e1 e2
    constructor <;> linarith

theorem cos_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ∧
         Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  have e := Real.cos_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sin_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ∧
         Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.sin x ∧ Real.sin x ≤ hi := by
  have e := Real.sin_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sq_lo_pos {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdl : d ≤ lo) : d^2 ≤ x^2 :=
  pow_le_pow_left₀ hd (le_trans hdl h.1) 2
theorem sq_lo_neg {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdh : hi ≤ -d) : d^2 ≤ x^2 := by
  have := pow_le_pow_left₀ hd (show d ≤ -x by linarith [h.2]) 2
  rwa [neg_sq] at this
theorem sq_lo_zero {x : ℝ} : (0:ℝ)^2 ≤ x^2 := by nlinarith [sq_nonneg x]

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem isq {x lo hi : ℝ} (h0 : 0 ≤ lo) (h : lo ≤ x ∧ x ≤ hi) : lo^2 ≤ x^2 ∧ x^2 ≤ hi^2 :=
  ⟨pow_le_pow_left₀ h0 h.1 2, pow_le_pow_left₀ (le_trans h0 h.1) h.2 2⟩

theorem ared (k : ℕ) (lo' hi' : ℝ) {x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi)
    (h : lo' ≤ lo - (k:ℝ) * (2 * 3.141593) ∧ hi - (k:ℝ) * (2 * 3.141592) ≤ hi') :
    lo' ≤ x - (k:ℝ) * (2 * Real.pi) ∧ x - (k:ℝ) * (2 * Real.pi) ≤ hi' := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m1 : (k:ℝ) * (2 * Real.pi) ≤ (k:ℝ) * (2 * 3.141593) := mul_le_mul_of_nonneg_left (by linarith) hk
  have m2 : (k:ℝ) * (2 * 3.141592) ≤ (k:ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith) hk
  constructor <;> linarith [hx.1, hx.2, h.1, h.2]

theorem PRe2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PRe N σ t ∧ PRe N σ t ≤ b1)
    (hY : a2 ≤ (σ-1) * rr N σ t + t * ii N σ t ∧ (σ-1) * rr N σ t + t * ii N σ t ≤ b2)
    (hZ : a3 ≤ ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ∧
      ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PRe2 N σ t ∧ PRe2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PRe2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem PIm2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PIm N σ t ∧ PIm N σ t ≤ b1)
    (hY : a2 ≤ t * rr N σ t - (σ-1) * ii N σ t ∧ t * rr N σ t - (σ-1) * ii N σ t ≤ b2)
    (hZ : a3 ≤ (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ∧
      (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PIm2 N σ t ∧ PIm2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PIm2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

end EM

-- @@PRELUDE_END

namespace EM
namespace RB2_H_c79

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb5 : (1609437912433167/1000000000000000) ≤ Real.log (((5:ℕ)):ℝ) ∧ Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/100000000000000) :=
  log_next 4 (by norm_num) 40 (693147180559479/500000000000000) (69314718056039/50000000000000) (1609437912433167/1000000000000000) (160943791243499/100000000000000) logb4.1 logb4.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb6 : (1791759469227121/1000000000000000) ≤ Real.log (((6:ℕ)):ℝ) ∧ Real.log (((6:ℕ)):ℝ) ≤ (358351893845789/200000000000000) :=
  log_next 5 (by norm_num) 40 (1609437912433167/1000000000000000) (160943791243499/100000000000000) (1791759469227121/1000000000000000) (358351893845789/200000000000000) logb5.1 logb5.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb7 : (1945910149054379/1000000000000000) ≤ Real.log (((7:ℕ)):ℝ) ∧ Real.log (((7:ℕ)):ℝ) ≤ (486477537264051/250000000000000) :=
  log_next 6 (by norm_num) 40 (1791759469227121/1000000000000000) (358351893845789/200000000000000) (1945910149054379/1000000000000000) (486477537264051/250000000000000) logb6.1 logb6.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb8 : (2079441541678901/1000000000000000) ≤ Real.log (((8:ℕ)):ℝ) ∧ Real.log (((8:ℕ)):ℝ) ≤ (2079441541680727/1000000000000000) :=
  log_next 7 (by norm_num) 40 (1945910149054379/1000000000000000) (486477537264051/250000000000000) (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) logb7.1 logb7.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb9 : (549306144333821/250000000000000) ≤ Real.log (((9:ℕ)):ℝ) ∧ Real.log (((9:ℕ)):ℝ) ≤ (2197224577337111/1000000000000000) :=
  log_next 8 (by norm_num) 40 (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) (549306144333821/250000000000000) (2197224577337111/1000000000000000) logb8.1 logb8.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb10 : (230258509299311/100000000000000) ≤ Real.log (((10:ℕ)):ℝ) ∧ Real.log (((10:ℕ)):ℝ) ≤ (1151292546497469/500000000000000) :=
  log_next 9 (by norm_num) 40 (549306144333821/250000000000000) (2197224577337111/1000000000000000) (230258509299311/100000000000000) (1151292546497469/500000000000000) logb9.1 logb9.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb11 : (1198947636398717/500000000000000) ≤ Real.log (((11:ℕ)):ℝ) ∧ Real.log (((11:ℕ)):ℝ) ≤ (2397895272799263/1000000000000000) :=
  log_next 10 (by norm_num) 40 (230258509299311/100000000000000) (1151292546497469/500000000000000) (1198947636398717/500000000000000) (2397895272799263/1000000000000000) logb10.1 logb10.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb12 : (2484906649787063/1000000000000000) ≤ Real.log (((12:ℕ)):ℝ) ∧ Real.log (((12:ℕ)):ℝ) ≤ (2484906649788893/1000000000000000) :=
  log_next 11 (by norm_num) 40 (1198947636398717/500000000000000) (2397895272799263/1000000000000000) (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) logb11.1 logb11.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb13 : (2564949357460599/1000000000000000) ≤ Real.log (((13:ℕ)):ℝ) ∧ Real.log (((13:ℕ)):ℝ) ≤ (256494935746243/100000000000000) :=
  log_next 12 (by norm_num) 40 (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) (2564949357460599/1000000000000000) (256494935746243/100000000000000) logb12.1 logb12.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb14 : (32988216620179/12500000000000) ≤ Real.log (((14:ℕ)):ℝ) ∧ Real.log (((14:ℕ)):ℝ) ≤ (329882166202019/125000000000000) :=
  log_next 13 (by norm_num) 40 (2564949357460599/1000000000000000) (256494935746243/100000000000000) (32988216620179/12500000000000) (329882166202019/125000000000000) logb13.1 logb13.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb15 : (2708050201101271/1000000000000000) ≤ Real.log (((15:ℕ)):ℝ) ∧ Real.log (((15:ℕ)):ℝ) ≤ (10578321098059/3906250000000) :=
  log_next 14 (by norm_num) 40 (32988216620179/12500000000000) (329882166202019/125000000000000) (2708050201101271/1000000000000000) (10578321098059/3906250000000) logb14.1 logb14.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb16 : (1386294361119421/500000000000000) ≤ Real.log (((16:ℕ)):ℝ) ∧ Real.log (((16:ℕ)):ℝ) ≤ (693147180560169/250000000000000) :=
  log_next 15 (by norm_num) 40 (2708050201101271/1000000000000000) (10578321098059/3906250000000) (1386294361119421/500000000000000) (693147180560169/250000000000000) logb15.1 logb15.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb17 : (708303336013819/250000000000000) ≤ Real.log (((17:ℕ)):ℝ) ∧ Real.log (((17:ℕ)):ℝ) ≤ (2833213344057111/1000000000000000) :=
  log_next 16 (by norm_num) 40 (1386294361119421/500000000000000) (693147180560169/250000000000000) (708303336013819/250000000000000) (2833213344057111/1000000000000000) logb16.1 logb16.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb18 : (361296469736903/125000000000000) ≤ Real.log (((18:ℕ)):ℝ) ∧ Real.log (((18:ℕ)):ℝ) ≤ (144518587894853/50000000000000) :=
  log_next 17 (by norm_num) 40 (708303336013819/250000000000000) (2833213344057111/1000000000000000) (361296469736903/125000000000000) (144518587894853/50000000000000) logb17.1 logb17.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb25 : (402359478108407/125000000000000) ≤ Real.log (((25:ℕ)):ℝ) ∧ Real.log (((25:ℕ)):ℝ) ≤ (3218875824869099/1000000000000000) :=
  log_next 24 (by norm_num) 40 (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) (402359478108407/125000000000000) (3218875824869099/1000000000000000) logb24.1 logb24.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb26 : (3258096538020537/1000000000000000) ≤ Real.log (((26:ℕ)):ℝ) ∧ Real.log (((26:ℕ)):ℝ) ≤ (3258096538022381/1000000000000000) :=
  log_next 25 (by norm_num) 40 (402359478108407/125000000000000) (3218875824869099/1000000000000000) (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) logb25.1 logb25.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb27 : (411979608250423/125000000000000) ≤ Real.log (((27:ℕ)):ℝ) ∧ Real.log (((27:ℕ)):ℝ) ≤ (3295836866005229/1000000000000000) :=
  log_next 26 (by norm_num) 40 (3258096538020537/1000000000000000) (3258096538022381/1000000000000000) (411979608250423/125000000000000) (3295836866005229/1000000000000000) logb26.1 logb26.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb28 : (1666102255087129/500000000000000) ≤ Real.log (((28:ℕ)):ℝ) ∧ Real.log (((28:ℕ)):ℝ) ≤ (416525563772013/125000000000000) :=
  log_next 27 (by norm_num) 40 (411979608250423/125000000000000) (3295836866005229/1000000000000000) (1666102255087129/500000000000000) (416525563772013/125000000000000) logb27.1 logb27.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb29 : (420911978748191/125000000000000) ≤ Real.log (((29:ℕ)):ℝ) ∧ Real.log (((29:ℕ)):ℝ) ≤ (26938366639899/8000000000000) :=
  log_next 28 (by norm_num) 40 (1666102255087129/500000000000000) (416525563772013/125000000000000) (420911978748191/125000000000000) (26938366639899/8000000000000) logb28.1 logb28.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-387174549/400000000) ≤ Real.cos (3477/1024) ∧ Real.cos (3477/1024) ≤ (-2419840931/2500000000)) ∧ ((-627988749/2500000000) ≤ Real.sin (3477/1024) ∧ Real.sin (3477/1024) ≤ (-502390999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (147/256) 147 256 (2817103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 146 256 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1866687797/2000000000) ≤ Real.cos (2841/1024) ∧ Real.cos (2841/1024) ≤ (-1166679873/1250000000)) ∧ ((1794917597/5000000000) ≤ Real.sin (2841/1024) ∧ Real.sin (2841/1024) ≤ (717967039/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (147/256) 147 256 (8927869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 146 256 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1091965959/1250000000) ≤ Real.cos (1041/2048) ∧ Real.cos (1041/2048) ≤ (8735727673/10000000000)) ∧ ((4866935589/10000000000) ≤ Real.sin (1041/2048) ∧ Real.sin (1041/2048) ≤ (486693559/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (147/256) 147 256 (7568427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 146 256 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-442934909/500000000) ≤ Real.cos (3711/1024) ∧ Real.cos (3711/1024) ≤ (-8858698179/10000000000)) ∧ ((-2319669511/5000000000) ≤ Real.sin (3711/1024) ∧ Real.sin (3711/1024) ≤ (-4639339021/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (147/256) 147 256 (6658219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 146 256 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9935925517/10000000000) ≤ Real.cos (3159/512) ∧ Real.cos (3159/512) ≤ (4967962759/5000000000)) ∧ ((-1130214189/10000000000) ≤ Real.sin (3159/512) ∧ Real.sin (3159/512) ≤ (-282553547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (147/256) 147 256 (5996401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 146 256 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-903550891/2000000000) ≤ Real.cos (4177/2048) ∧ Real.cos (4177/2048) ≤ (-2258877227/5000000000)) ∧ ((8921316869/10000000000) ≤ Real.sin (4177/2048) ∧ Real.sin (4177/2048) ≤ (892131687/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (147/256) 147 256 (5488435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 146 256 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7233076237/10000000000) ≤ Real.cos (7995/2048) ∧ Real.cos (7995/2048) ≤ (-1808269059/2500000000)) ∧ ((-107894679/156250000) ≤ Real.sin (7995/2048) ∧ Real.sin (7995/2048) ≤ (-1381051891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (147/256) 147 256 (1270833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 146 256 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3711308327/5000000000) ≤ Real.cos (2841/512) ∧ Real.cos (2841/512) ≤ (1484523331/2000000000)) ∧ ((-6701101551/10000000000) ≤ Real.sin (2841/512) ∧ Real.sin (2841/512) ≤ (-134022031/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (147/256) 147 256 (2375449/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 146 256 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1481222943/2000000000) ≤ Real.cos (1509/2048) ∧ Real.cos (1509/2048) ≤ (1851528679/2500000000)) ∧ ((3359667573/5000000000) ≤ Real.sin (1509/2048) ∧ Real.sin (1509/2048) ≤ (6719335147/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (147/256) 147 256 (4471991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 146 256 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-596070447/1250000000) ≤ Real.cos (4235/2048) ∧ Real.cos (4235/2048) ≤ (-190742543/400000000)) ∧ ((1757962473/2000000000) ≤ Real.sin (4235/2048) ∧ Real.sin (4235/2048) ≤ (4394906183/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (147/256) 147 256 (1058455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 146 256 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9900587789/10000000000) ≤ Real.cos (6723/2048) ∧ Real.cos (6723/2048) ≤ (-2475146947/2500000000)) ∧ ((-351635593/2500000000) ≤ Real.sin (6723/2048) ∧ Real.sin (6723/2048) ≤ (-1406542371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (147/256) 147 256 (4027481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 146 256 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-306961127/1000000000) ≤ Real.cos (2253/512) ∧ Real.cos (2253/512) ≤ (-3069611269/10000000000)) ∧ ((-2379305133/2500000000) ≤ Real.sin (2253/512) ∧ Real.sin (2253/512) ≤ (-9517220531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (147/256) 147 256 (3846559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 146 256 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1322778701/2000000000) ≤ Real.cos (11131/2048) ∧ Real.cos (11131/2048) ≤ (3306946753/5000000000)) ∧ ((-3750213751/5000000000) ≤ Real.sin (11131/2048) ∧ Real.sin (11131/2048) ≤ (-7500427501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (147/256) 147 256 (1843153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 146 256 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1241709829/1250000000) ≤ Real.cos (59/512) ∧ Real.cos (59/512) ≤ (9933678633/10000000000)) ∧ ((1149795121/10000000000) ≤ Real.sin (59/512) ∧ Real.sin (59/512) ≤ (574897561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (147/256) 147 256 (3543121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 146 256 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((657823449/1250000000) ≤ Real.cos (1041/1024) ∧ Real.cos (1041/1024) ≤ (5262587593/10000000000)) ∧ ((4251622391/5000000000) ≤ Real.sin (1041/1024) ∧ Real.sin (1041/1024) ≤ (8503244783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (147/256) 147 256 (1707109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 146 256 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2883325023/10000000000) ≤ Real.cos (477/256) ∧ Real.cos (477/256) ≤ (-1441662511/5000000000)) ∧ ((2393825871/2500000000) ≤ Real.sin (477/256) ∧ Real.sin (477/256) ≤ (1915060697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (147/256) 147 256 (25761/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 146 256 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-221695621/250000000) ≤ Real.cos (2725/1024) ∧ Real.cos (2725/1024) ≤ (-8867824839/10000000000)) ∧ ((2310935017/5000000000) ≤ Real.sin (2725/1024) ∧ Real.sin (2725/1024) ≤ (924374007/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (147/256) 147 256 (3190939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 146 256 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-962449293/1000000000) ≤ Real.cos (6997/2048) ∧ Real.cos (6997/2048) ≤ (-9624492929/10000000000)) ∧ ((-2714615233/10000000000) ≤ Real.sin (6997/2048) ∧ Real.sin (6997/2048) ≤ (-42415863/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (147/256) 147 256 (1546697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 146 256 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-685097633/1250000000) ≤ Real.cos (8463/2048) ∧ Real.cos (8463/2048) ≤ (-5480781063/10000000000)) ∧ ((-8364271573/10000000000) ≤ Real.sin (8463/2048) ∧ Real.sin (8463/2048) ≤ (-2091067893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (147/256) 147 256 (3003611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 146 256 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((507006413/5000000000) ≤ Real.cos (9859/2048) ∧ Real.cos (9859/2048) ≤ (1014012827/10000000000)) ∧ ((-9948456061/10000000000) ≤ Real.sin (9859/2048) ∧ Real.sin (9859/2048) ≤ (-497422803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (147/256) 147 256 (2920629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 146 256 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1705906859/2500000000) ≤ Real.cos (11189/2048) ∧ Real.cos (11189/2048) ≤ (6823627437/10000000000)) ∧ ((-7310137387/10000000000) ≤ Real.sin (11189/2048) ∧ Real.sin (11189/2048) ≤ (-3655068693/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (147/256) 147 256 (710911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 146 256 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1225281269/1250000000) ≤ Real.cos (3115/512) ∧ Real.cos (3115/512) ≤ (9802250153/10000000000)) ∧ ((-989430639/5000000000) ≤ Real.sin (3115/512) ∧ Real.sin (3115/512) ≤ (-1978861277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (147/256) 147 256 (1385989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (21923/131072) :=
  rpow_hi 23 (by norm_num) (73/128) 146 256 (21923/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((2307472621/2500000000) ≤ Real.cos (809/2048) ∧ Real.cos (809/2048) ≤ (1845978097/2000000000)) ∧ ((48103277/125000000) ≤ Real.sin (809/2048) ∧ Real.sin (809/2048) ≤ (3848262161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (147/256) 147 256 (84533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (684713/4194304) :=
  rpow_hi 24 (by norm_num) (73/128) 146 256 (684713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((569143899/1000000000) ≤ Real.cos (1977/2048) ∧ Real.cos (1977/2048) ≤ (5691438991/10000000000)) ∧ ((1027797419/1250000000) ≤ Real.sin (1977/2048) ∧ Real.sin (1977/2048) ≤ (8222379353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (147/256) 147 256 (2642385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2675825/16777216) :=
  rpow_hi 25 (by norm_num) (73/128) 146 256 (2675825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((580683309/10000000000) ≤ Real.cos (1549/1024) ∧ Real.cos (1549/1024) ≤ (58068331/1000000000)) ∧ ((2495781527/2500000000) ≤ Real.sin (1549/1024) ∧ Real.sin (1549/1024) ≤ (9983126109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (645885/4194304) ≤ (((26:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (147/256) 147 256 (645885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (654159/4194304) :=
  rpow_hi 26 (by norm_num) (73/128) 146 256 (654159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 148 256 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((2:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (11268417/16777216) :=
  rpow_hi 2 (by norm_num) (147/256) 147 256 (11268417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 148 256 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((3:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4463937/8388608) :=
  rpow_hi 3 (by norm_num) (147/256) 147 256 (4463937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 148 256 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (473027/1048576) :=
  rpow_hi 4 (by norm_num) (147/256) 147 256 (473027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 148 256 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (416139/1048576) :=
  rpow_hi 5 (by norm_num) (147/256) 147 256 (416139/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 148 256 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((6:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2998203/8388608) :=
  rpow_hi 6 (by norm_num) (147/256) 147 256 (2998203/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 148 256 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((7:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (686055/2097152) :=
  rpow_hi 7 (by norm_num) (147/256) 147 256 (686055/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 148 256 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((8:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (5083337/16777216) :=
  rpow_hi 8 (by norm_num) (147/256) 147 256 (5083337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 148 256 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4750903/16777216) :=
  rpow_hi 9 (by norm_num) (147/256) 147 256 (4750903/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 148 256 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((10:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1117999/4194304) :=
  rpow_hi 10 (by norm_num) (147/256) 147 256 (1117999/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 148 256 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((11:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4233825/16777216) :=
  rpow_hi 11 (by norm_num) (147/256) 147 256 (4233825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 148 256 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((12:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2013743/8388608) :=
  rpow_hi 12 (by norm_num) (147/256) 147 256 (2013743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 148 256 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((13:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (961641/4194304) :=
  rpow_hi 13 (by norm_num) (147/256) 147 256 (961641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 148 256 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((14:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3686311/16777216) :=
  rpow_hi 14 (by norm_num) (147/256) 147 256 (3686311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 148 256 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((15:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1771563/8388608) :=
  rpow_hi 15 (by norm_num) (147/256) 147 256 (1771563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 148 256 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((16:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3414223/16777216) :=
  rpow_hi 16 (by norm_num) (147/256) 147 256 (3414223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 148 256 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((17:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3297413/16777216) :=
  rpow_hi 17 (by norm_num) (147/256) 147 256 (3297413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 148 256 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((18:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (99717/524288) :=
  rpow_hi 18 (by norm_num) (147/256) 147 256 (99717/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 148 256 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((19:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3093399/16777216) :=
  rpow_hi 19 (by norm_num) (147/256) 147 256 (3093399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 148 256 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((20:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (93863/524288) :=
  rpow_hi 20 (by norm_num) (147/256) 147 256 (93863/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 148 256 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((21:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1460317/8388608) :=
  rpow_hi 21 (by norm_num) (147/256) 147 256 (1460317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 148 256 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((22:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2843649/16777216) :=
  rpow_hi 22 (by norm_num) (147/256) 147 256 (2843649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 148 256 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((23:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2771983/16777216) :=
  rpow_hi 23 (by norm_num) (147/256) 147 256 (2771983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (37/64) 148 256 (2671683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((24:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2705061/16777216) :=
  rpow_hi 24 (by norm_num) (147/256) 147 256 (2705061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-9359481147/10000000000) ≤ Real.cos (5697/2048) ∧ Real.cos (5697/2048) ≤ (-4679740573/5000000000)) ∧ ((352137937/1000000000) ≤ Real.sin (5697/2048) ∧ Real.sin (5697/2048) ≤ (3521379371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((8690200149/10000000000) ≤ Real.cos (265/512) ∧ Real.cos (265/512) ≤ (173804003/200000000)) ∧ ((4947769331/10000000000) ≤ Real.sin (265/512) ∧ Real.sin (265/512) ≤ (1236942333/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-8808351371/10000000000) ≤ Real.cos (1861/512) ∧ Real.cos (1861/512) ≤ (-880835137/1000000000)) ∧ ((-2367115657/5000000000) ≤ Real.sin (1861/512) ∧ Real.sin (1861/512) ≤ (-4734231313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-2315323129/5000000000) ≤ Real.cos (4203/2048) ∧ Real.cos (4203/2048) ≤ (-4630646257/10000000000)) ∧ ((4431622593/5000000000) ≤ Real.sin (4203/2048) ∧ Real.sin (4203/2048) ≤ (8863245187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-1783643703/2500000000) ≤ Real.cos (1003/256) ∧ Real.cos (1003/256) ≤ (-7134574811/10000000000)) ∧ ((-218968289/312500000) ≤ Real.sin (1003/256) ∧ Real.sin (1003/256) ≤ (-7006985247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((3758378993/5000000000) ≤ Real.cos (11393/2048) ∧ Real.cos (11393/2048) ≤ (7516757987/10000000000)) ∧ ((-1648831961/2500000000) ≤ Real.sin (11393/2048) ∧ Real.sin (11393/2048) ≤ (-6595327843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((1825890371/2500000000) ≤ Real.cos (385/512) ∧ Real.cos (385/512) ≤ (1460712297/2000000000)) ∧ ((1707666347/2500000000) ≤ Real.sin (385/512) ∧ Real.sin (385/512) ≤ (6830665389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-2452658359/5000000000) ≤ Real.cos (4267/2048) ∧ Real.cos (4267/2048) ≤ (-4905316717/10000000000)) ∧ ((4357116819/5000000000) ≤ Real.sin (4267/2048) ∧ Real.sin (4267/2048) ≤ (8714233639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-2906523127/10000000000) ≤ Real.cos (9047/2048) ∧ Real.cos (9047/2048) ≤ (-1453261563/5000000000)) ∧ ((-9568287377/10000000000) ≤ Real.sin (9047/2048) ∧ Real.sin (9047/2048) ≤ (-598017961/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((6744708379/10000000000) ≤ Real.cos (11167/2048) ∧ Real.cos (11167/2048) ≤ (337235419/500000000)) ∧ ((-7383014891/10000000000) ≤ Real.sin (11167/2048) ∧ Real.sin (11167/2048) ≤ (-738301489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((9911285989/10000000000) ≤ Real.cos (273/2048) ∧ Real.cos (273/2048) ≤ (991128599/1000000000)) ∧ ((1329063593/10000000000) ≤ Real.sin (273/2048) ∧ Real.sin (273/2048) ≤ (664531797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((638514257/1250000000) ≤ Real.cos (2119/2048) ∧ Real.cos (2119/2048) ≤ (5108114057/10000000000)) ∧ ((1719385597/2000000000) ≤ Real.sin (2119/2048) ∧ Real.sin (2119/2048) ≤ (4298463993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-765121319/2500000000) ≤ Real.cos (1927/1024) ∧ Real.cos (1927/1024) ≤ (-122419411/400000000)) ∧ ((952015913/1000000000) ≤ Real.sin (1927/1024) ∧ Real.sin (1927/1024) ≤ (9520159131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-4785528343/5000000000) ≤ Real.cos (1759/512) ∧ Real.cos (1759/512) ≤ (-1914211337/2000000000)) ∧ ((-1448695441/5000000000) ≤ Real.sin (1759/512) ∧ Real.sin (1759/512) ≤ (-2897390881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-5312245191/10000000000) ≤ Real.cos (1063/256) ∧ Real.cos (1063/256) ≤ (-531224519/1000000000)) ∧ ((-2118077711/2500000000) ≤ Real.sin (1063/256) ∧ Real.sin (1063/256) ≤ (-8472310843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((606479879/5000000000) ≤ Real.cos (2475/512) ∧ Real.cos (2475/512) ≤ (1212959759/10000000000)) ∧ ((-9926163843/10000000000) ≤ Real.sin (2475/512) ∧ Real.sin (2475/512) ≤ (-4963081921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((6972096997/10000000000) ≤ Real.cos (11231/2048) ∧ Real.cos (11231/2048) ≤ (3486048499/5000000000)) ∧ ((-1792168091/2500000000) ≤ Real.sin (11231/2048) ∧ Real.sin (11231/2048) ≤ (-7168672363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((2286765897/2500000000) ≤ Real.cos (213/512) ∧ Real.cos (213/512) ≤ (9147063589/10000000000)) ∧ ((1010297843/2500000000) ≤ Real.sin (213/512) ∧ Real.sin (213/512) ≤ (4041191373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((344847461/625000000) ≤ Real.cos (505/512) ∧ Real.cos (505/512) ≤ (5517559377/10000000000)) ∧ ((4170028133/5000000000) ≤ Real.sin (505/512) ∧ Real.sin (505/512) ≤ (8340056267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((366084573/10000000000) ≤ Real.cos (1571/1024) ∧ Real.cos (1571/1024) ≤ (183042287/5000000000)) ∧ ((9993296857/10000000000) ≤ Real.sin (1571/1024) ∧ Real.sin (1571/1024) ≤ (4996648429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-2356336587/5000000000) ≤ Real.cos (2111/1024) ∧ Real.cos (2111/1024) ≤ (-4712673173/10000000000)) ∧ ((4409952141/5000000000) ≤ Real.sin (2111/1024) ∧ Real.sin (2111/1024) ≤ (8819904283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (1264077/8388608) ≤ (((27:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (147/256) 147 256 (1264077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((27:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1280459/8388608) :=
  rpow_hi 27 (by norm_num) (73/128) 146 256 (1280459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-8409453551/10000000000) ≤ Real.cos (5263/2048) ∧ Real.cos (5263/2048) ≤ (-168189071/200000000)) ∧ ((5411200511/10000000000) ≤ Real.sin (5263/2048) ∧ Real.sin (5263/2048) ≤ (10568751/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (1237953/8388608) ≤ (((28:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (147/256) 147 256 (1237953/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((28:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2508349/16777216) :=
  rpow_hi 28 (by norm_num) (73/128) 146 256 (2508349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((-2491694849/2500000000) ≤ Real.cos (6267/2048) ∧ Real.cos (6267/2048) ≤ (-1993355879/2000000000)) ∧ ((101804691/1250000000) ≤ Real.sin (6267/2048) ∧ Real.sin (6267/2048) ≤ (814437529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (606629/4194304) ≤ (((29:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (147/256) 147 256 (606629/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((29:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2458649/16777216) :=
  rpow_hi 29 (by norm_num) (73/128) 146 256 (2458649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (37/64) 148 256 (326171/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((25:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1321195/8388608) :=
  rpow_hi 25 (by norm_num) (147/256) 147 256 (1321195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (637717/4194304) ≤ (((26:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (37/64) 148 256 (637717/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((26:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2583545/16777216) :=
  rpow_hi 26 (by norm_num) (147/256) 147 256 (2583545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (149/256) 149 256 (2801889/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 148 256 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (149/256) 149 256 (4425785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 148 256 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (149/256) 149 256 (1871725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 148 256 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (149/256) 149 256 (410939/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 148 256 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (149/256) 149 256 (5913047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 148 256 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (149/256) 149 256 (5405629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 148 256 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (149/256) 149 256 (5001417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 148 256 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (149/256) 149 256 (4670041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 148 256 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (149/256) 149 256 (549033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 148 256 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (149/256) 149 256 (1038811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 148 256 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (149/256) 149 256 (123439/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 148 256 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (149/256) 149 256 (3770247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 148 256 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (149/256) 149 256 (3611081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 148 256 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (149/256) 149 256 (3468947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 148 256 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (149/256) 149 256 (3341059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 148 256 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (149/256) 149 256 (403153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 148 256 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (149/256) 149 256 (779923/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 148 256 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (149/256) 149 256 (377881/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 148 256 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (149/256) 149 256 (1467065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 148 256 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (149/256) 149 256 (2851981/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 148 256 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 150 256 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((2:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (11207561/16777216) :=
  rpow_hi 2 (by norm_num) (149/256) 149 256 (11207561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 150 256 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((3:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (8851575/16777216) :=
  rpow_hi 3 (by norm_num) (149/256) 149 256 (8851575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 150 256 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((4:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (7486905/16777216) :=
  rpow_hi 4 (by norm_num) (149/256) 149 256 (7486905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 150 256 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((5:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (6575029/16777216) :=
  rpow_hi 5 (by norm_num) (149/256) 149 256 (6575029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 150 256 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((6:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1478263/4194304) :=
  rpow_hi 6 (by norm_num) (149/256) 149 256 (1478263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 150 256 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((7:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2702817/8388608) :=
  rpow_hi 7 (by norm_num) (149/256) 149 256 (2702817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 150 256 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((8:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2500711/8388608) :=
  rpow_hi 8 (by norm_num) (149/256) 149 256 (2500711/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 150 256 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((9:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2335023/8388608) :=
  rpow_hi 9 (by norm_num) (149/256) 149 256 (2335023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 150 256 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((10:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4392269/16777216) :=
  rpow_hi 10 (by norm_num) (149/256) 149 256 (4392269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 150 256 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((11:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4155249/16777216) :=
  rpow_hi 11 (by norm_num) (149/256) 149 256 (4155249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 150 256 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((12:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3950053/16777216) :=
  rpow_hi 12 (by norm_num) (149/256) 149 256 (3950053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 150 256 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((13:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (942563/4194304) :=
  rpow_hi 13 (by norm_num) (149/256) 149 256 (942563/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 150 256 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((14:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1805543/8388608) :=
  rpow_hi 14 (by norm_num) (149/256) 149 256 (1805543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 150 256 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((15:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (433619/2097152) :=
  rpow_hi 15 (by norm_num) (149/256) 149 256 (433619/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 150 256 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((16:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (417633/2097152) :=
  rpow_hi 16 (by norm_num) (149/256) 149 256 (417633/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 150 256 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((17:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3225229/16777216) :=
  rpow_hi 17 (by norm_num) (149/256) 149 256 (3225229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 150 256 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((18:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3119697/16777216) :=
  rpow_hi 18 (by norm_num) (149/256) 149 256 (3119697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 150 256 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((19:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3023053/16777216) :=
  rpow_hi 19 (by norm_num) (149/256) 149 256 (3023053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 150 256 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((20:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2934135/16777216) :=
  rpow_hi 20 (by norm_num) (149/256) 149 256 (2934135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((81465951/1000000000) ≤ Real.cos (4909/1024) ∧ Real.cos (4909/1024) ≤ (814659511/10000000000)) ∧ ((-4983380627/5000000000) ≤ Real.sin (4909/1024) ∧ Real.sin (4909/1024) ≤ (-9966761253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp277 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 150 256 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((21:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1425993/8388608) :=
  rpow_hi 21 (by norm_num) (149/256) 149 256 (1425993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (151/256) 151 256 (11147029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 150 256 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (151/256) 151 256 (8775923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 150 256 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (151/256) 151 256 (7406251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 150 256 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (151/256) 151 256 (6492869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 150 256 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (151/256) 151 256 (5830853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 150 256 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (151/256) 151 256 (665509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 150 256 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (151/256) 151 256 (2460411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 150 256 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (151/256) 151 256 (143455/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 150 256 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (151/256) 151 256 (2156979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 150 256 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (151/256) 151 256 (2039063/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 150 256 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (151/256) 151 256 (484263/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 150 256 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (151/256) 151 256 (461931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 150 256 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (151/256) 151 256 (221087/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 150 256 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (151/256) 151 256 (3396327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 150 256 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (151/256) 151 256 (3269467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 150 256 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (151/256) 151 256 (3154619/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 150 256 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (151/256) 151 256 (762509/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 150 256 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (151/256) 151 256 (2954301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 150 256 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 152 256 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((2:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5573517/8388608) :=
  rpow_hi 2 (by norm_num) (151/256) 151 256 (5573517/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 152 256 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((3:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1096991/2097152) :=
  rpow_hi 3 (by norm_num) (151/256) 151 256 (1096991/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 152 256 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((4:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (462891/1048576) :=
  rpow_hi 4 (by norm_num) (151/256) 151 256 (462891/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 152 256 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((5:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3246437/8388608) :=
  rpow_hi 5 (by norm_num) (151/256) 151 256 (3246437/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 152 256 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((6:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2915429/8388608) :=
  rpow_hi 6 (by norm_num) (151/256) 151 256 (2915429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 152 256 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((7:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5324077/16777216) :=
  rpow_hi 7 (by norm_num) (151/256) 151 256 (5324077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 152 256 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((8:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4920827/16777216) :=
  rpow_hi 8 (by norm_num) (151/256) 151 256 (4920827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 152 256 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (((9:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4590565/16777216) :=
  rpow_hi 9 (by norm_num) (151/256) 151 256 (4590565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 152 256 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (((10:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4313963/16777216) :=
  rpow_hi 10 (by norm_num) (151/256) 151 256 (4313963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 152 256 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (((11:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4078131/16777216) :=
  rpow_hi 11 (by norm_num) (151/256) 151 256 (4078131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 152 256 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp336 : (((12:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3874109/16777216) :=
  rpow_hi 12 (by norm_num) (151/256) 151 256 (3874109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp337 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 152 256 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp338 : (((13:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3695453/16777216) :=
  rpow_hi 13 (by norm_num) (151/256) 151 256 (3695453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp339 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 152 256 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp340 : (((14:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3537397/16777216) :=
  rpow_hi 14 (by norm_num) (151/256) 151 256 (3537397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp341 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 152 256 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp342 : (((15:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (849083/4194304) :=
  rpow_hi 15 (by norm_num) (151/256) 151 256 (849083/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 152 256 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp344 : (((16:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (102171/524288) :=
  rpow_hi 16 (by norm_num) (151/256) 151 256 (102171/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp345 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 152 256 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((17:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (49291/262144) :=
  rpow_hi 17 (by norm_num) (151/256) 151 256 (49291/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 152 256 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((18:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3050041/16777216) :=
  rpow_hi 18 (by norm_num) (151/256) 151 256 (3050041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 152 256 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((19:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1477153/8388608) :=
  rpow_hi 19 (by norm_num) (151/256) 151 256 (1477153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-163076001/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3248431793/5000000000) := imul_px (-163076001/250000000) (-3248431793/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-85408927/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1670743307/10000000000) := imul_px (-85408927/500000000) (-1670743307/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (86923999/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1751568207/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-85408927/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1670743307/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4995115439/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4959682781/10000000000) := imul_px (-4995115439/10000000000) (-4959682781/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (23651041/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1936806359/10000000000) := imul_nn (23651041/125000000) (1936806359/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1518155479/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1456546367/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9195237/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (66515763/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1965356081/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3972309679/10000000000) := imul_nn (1965356081/5000000000) (3972309679/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1088738651/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (13910003/62500000) := imul_nn (1088738651/5000000000) (13910003/62500000) hp4 hs4 (by norm_num)
  have hS4 : (2412556683/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (157235207/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1180691021/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (622915883/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-177402701/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-701094203/2000000000) := imul_px (-177402701/500000000) (-701094203/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-93613969/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-45544281/250000000) := imul_px (-93613969/500000000) (-45544281/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1135497337/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-989707703/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (244551331/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (167473073/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3548700349/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (894665371/2500000000) := imul_nn (3548700349/10000000000) (894665371/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-26788869/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-95566931/2500000000) := imul_px (-26788869/625000000) (-95566931/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (603300753/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2588953781/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30240379/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (35953071/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-9427249/62500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-729437167/5000000000) := imul_px (-9427249/62500000) (-729437167/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2908794517/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1475230057/5000000000) := imul_nn (2908794517/10000000000) (1475230057/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (226210793/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1130079447/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (118771011/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1619042341/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1112202787/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2176638927/10000000000) := imul_px (-1112202787/5000000000) (-2176638927/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-531245297/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-415322169/2000000000) := imul_px (-531245297/2500000000) (-415322169/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-659781201/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-26163987/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (844294087/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1161473837/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (521984083/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (85362203/400000000) := imul_nn (521984083/2500000000) (85362203/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-482372239/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1882128543/10000000000) := imul_px (-482372239/2500000000) (-1882128543/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (76837393/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (217499119/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1085194869/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-360327353/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1960397047/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2005728079/10000000000) := imul_nn (1960397047/10000000000) (2005728079/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1775944509/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1822420239/10000000000) := imul_nn (1775944509/10000000000) (1822420239/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2728770977/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1546611837/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (17268741/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1101765533/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1232848817/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-296338011/2500000000) := imul_px (-1232848817/10000000000) (-296338011/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2208328367/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2196172/9765625) := imul_nn (2208328367/10000000000) (2196172/9765625) hp11 hs11 (by norm_num)
  have hS11 : (18699027/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (190787163/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2899078007/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3350645661/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2402693141/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-593460271/2500000000) := imul_px (-2402693141/10000000000) (-593460271/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-18034987/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-15903651/500000000) := imul_px (-18034987/500000000) (-15903651/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-906770981/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-232984727/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2538378267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3032572641/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29181917/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-137051501/2000000000) := imul_px (-29181917/400000000) (-137051501/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-442008123/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1087997921/5000000000) := imul_px (-442008123/2000000000) (-1087997921/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-818159453/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1151226959/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (82084413/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (856576799/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1438580233/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (11863971/80000000) := imul_nn (1438580233/10000000000) (11863971/80000000) hp14 hc14 (by norm_num)
  have hi14 : (-839032359/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-102192833/625000000) := imul_px (-839032359/5000000000) (-102192833/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-197738673/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (41471177/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-674863533/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-778508529/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1047779619/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2122406697/10000000000) := imul_nn (1047779619/5000000000) (2122406697/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (223698657/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (264719487/10000000000) := imul_nn (223698657/10000000000) (264719487/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (379564113/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2454176113/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1126028409/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-256894521/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1055066167/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1098632537/10000000000) := imul_nn (1055066167/10000000000) (1098632537/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (860280281/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1759195691/10000000000) := imul_nn (860280281/5000000000) (1759195691/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (738221683/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (71056173/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (594532153/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1245406649/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-118202673/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-548849161/10000000000) := imul_px (-118202673/2000000000) (-548849161/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (938244423/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (238538653/1250000000) := imul_nn (938244423/5000000000) (238538653/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2361873367/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3003959489/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2471020999/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3153715873/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-857197677/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1678003747/10000000000) := imul_px (-857197677/5000000000) (-1678003747/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (53915393/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (905592103/10000000000) := imul_nn (53915393/625000000) (905592103/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (647478013/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (662977871/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3333667287/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (507413497/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1800129239/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-353902553/2000000000) := imul_px (-1800129239/10000000000) (-353902553/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-524138221/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-120719243/2500000000) := imul_px (-524138221/10000000000) (-120719243/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-576325613/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-443557023/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1404764533/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (894107751/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-504027561/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-483031763/5000000000) := imul_px (-504027561/5000000000) (-483031763/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-9531827/62500000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-743736931/5000000000) := imul_px (-9531827/62500000) (-743736931/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-540176587/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1409620549/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (642218373/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1044478571/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (158882171/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (196476739/10000000000) := imul_nn (158882171/10000000000) (196476739/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1754398869/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-345994157/2000000000) := imul_px (-1754398869/10000000000) (-345994157/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2001824177/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-121314381/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-469962123/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (358986357/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718037/1048576) (5739499/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11189/2048) (10731/1048576) (by norm_num) hx22
  have hc22r : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (13796877/20000000) := cos_encl2 _ (11189/2048) (isub (1349691809/2000000000) (13796877/20000000) (imul_nn (1705817527/2500000000) (6823627437/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-74811063/10000000000) (74811063/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7239922403/10000000000) := sin_encl2 _ (11189/2048) (iadd (-3689984783/5000000000) (-7239922403/10000000000) (imul_py (-7310137387/10000000000) (-3654877291/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-69832179/10000000000) (69832179/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (13796877/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7239922403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (35744561/312500000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (295863113/2500000000) := imul_nn (35744561/312500000) (295863113/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-633030437/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-613563117/5000000000) := imul_px (-633030437/5000000000) (-613563117/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-34319929/400000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-14845679/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1736022997/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-868139877/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3184261/524288) (3195259/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3115/512) (5499/524288) (by norm_num) hx23
  have hc23r : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491150273/500000000) := cos_encl2 _ (3115/512) (isub (9780955677/10000000000) (491150273/500000000) (imul_nn (1225213873/1250000000) (9802250153/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20755307/10000000000) (20755307/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1875941429/10000000000) := sin_encl2 _ (3115/512) (iadd (-2081672279/10000000000) (-1875941429/10000000000) (imul_py (-989430639/5000000000) (-197875243/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-102811001/10000000000) (102811001/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (491150273/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1875941429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1616036531/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (410747049/2500000000) := imul_nn (1616036531/10000000000) (410747049/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-174089437/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-77487057/2500000000) := imul_px (-174089437/5000000000) (-77487057/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (379019153/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (806648419/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2084201871/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-235617621/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (402987/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (809/2048) (11221/1048576) (by norm_num) hx24
  have hc24r : (9188181057/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (927107143/1000000000) := cos_encl2 _ (809/2048) (isub (9188181057/10000000000) (927107143/1000000000) (imul_nn (4614681001/5000000000) (1845978097/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-8236189/2000000000) (8236189/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1874635551/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (986758219/2500000000) := sin_encl2 _ (809/2048) (iadd (1874635551/5000000000) (986758219/2500000000) (imul_nn (3848041817/10000000000) (3848262161/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19754143/2000000000) (19754143/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9188181057/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (927107143/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1874635551/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (986758219/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1481446283/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (23648229/156250000) := imul_nn (1481446283/10000000000) (23648229/156250000) hp24 hc24 (by norm_num)
  have hi24 : (604509609/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (64434641/1000000000) := imul_nn (604509609/10000000000) (64434641/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (2239484589/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1563391747/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-739846131/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-106748339/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2675825/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (11503859838597464537/256000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184148667064936284691/4096000000000000000) := imul_nn (11503859838597464537/256000000000000000) (184148667064936284691/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1001023/1048576) (1023425/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1977/2048) (11201/1048576) (by norm_num) hx25
  have hc25r : (700410243/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5779271319/10000000000) := cos_encl2 _ (1977/2048) (isub (700410243/1250000000) (5779271319/10000000000) (imul_nn (177847321/312500000) (5691438991/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-10979041/1250000000) (10979041/1250000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8161113679/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2070793977/2500000000) := sin_encl2 _ (1977/2048) (iadd (8161113679/10000000000) (2070793977/2500000000) (imul_nn (4110955117/5000000000) (8222379353/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-12159311/2000000000) (12159311/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (700410243/1250000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5779271319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8161113679/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2070793977/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (55156753/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (460872611/5000000000) := imul_nn (55156753/625000000) (460872611/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (160670313/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (165137121/1250000000) := imul_nn (160670313/1250000000) (165137121/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3121992637/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1012132179/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-97164879/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (787355273/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (645885/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (654159/4194304) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (93152238118545173367/2048000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186392444843722394629/4096000000000000000) := imul_nn (93152238118545173367/2048000000000000000) (186392444843722394629/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1574657/1048576) (1597695/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1549/1024) (11519/1048576) (by norm_num) hx26
  have hc26r : (117744973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (690351689/10000000000) := cos_encl2 _ (1549/1024) (isub (117744973/2500000000) (690351689/10000000000) (imul_nn (580648271/10000000000) (58068331/1000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-109668379/10000000000) (109668379/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9976144709/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9989505133/10000000000) := sin_encl2 _ (1549/1024) (iadd (9976144709/10000000000) (9989505133/10000000000) (imul_nn (9982523733/10000000000) (9983126109/10000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-398689/625000000) (398689/625000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (117744973/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (690351689/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9976144709/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9989505133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (1133229/156250000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (6729361/625000000) := imul_nn (1133229/156250000) (6729361/625000000) hp26 hc26 (by norm_num)
  have hi26 : (1536236339/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (48687493/312500000) := imul_nn (1536236339/10000000000) (48687493/312500000) hp26 hs26 (by norm_num)
  have hS26 : (3194519293/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1039049623/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1341906581/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2345355049/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-89293327/500000000) (-1360166417/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (468340467/250000000) (16378835083/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (14731977/78125000) (87481693/312500000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4708361299/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (1367876717/400000000) := iadd (4708361299/2500000000) (1367876717/400000000) (iadd (847387607/500000000) (31397503749/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2787307773/625000000) (58049794807/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-251942437/2500000000) (-571358661/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (19971072407/5000000000) (632937409/156250000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (4660288853/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (19115419741/10000000000) := isub (4660288853/10000000000) (19115419741/10000000000) (isub (45168283029/10000000000) (11811512911/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-46264357/10000000000) (-3088049/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (10723274699/5000000000) (10880323387/5000000000) hT hi26 (by norm_num)
  have hY := iadd (21400285041/10000000000) (5432441571/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (506252349/5000000000) (751914089/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-669453029/10000000000) (-163525157/2500000000) hM hi26 (by norm_num)
  have hYI := isub (833302663/5000000000) (2173281207/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976624846757/5000000000) (-1951369707583/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19631881713/10000000000) (5183081627/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-10515297849/5000000000) (-14152631951/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3015921009/10000000000) (1615048003/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-18014674689/10000000000) (-2184507189/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (142383473/10000000000) (13951531/625000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-304316258497/10000000000) (-299776505561/10000000000) hw hi26 (by norm_num)
  have hZI := isub (149959444517/5000000000) (304539482993/10000000000) g3 g4 (by norm_num)
  have hPR2 : (988852839/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (23461767277/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4534926739/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3851641033/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (988852839/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4534926739/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (73/128) (147/256) (57209/4096) (654159/4194304) (988852839/1250000000) (4534926739/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1778901/524288) (1781547/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3477/1024) (1323/524288) (by norm_num) hx2
  have hc2r : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836497091/5000000000) := cos_encl2 _ (3477/1024) (isub (-9685702449/10000000000) (-4836497091/5000000000) (imul_py (-387174549/400000000) (-4839666453/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1584681/2500000000) (1584681/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-796007/3200000) := sin_encl2 _ (3477/1024) (iadd (-1268190059/5000000000) (-796007/3200000) (imul_py (-627988749/2500000000) (-2511946997/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12212561/5000000000) (12212561/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9685702449/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4836497091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1268190059/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-796007/3200000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6505401977/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-161982413/250000000) := imul_px (-6505401977/10000000000) (-161982413/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-212944961/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1666225733/10000000000) := imul_px (-212944961/1250000000) (-1666225733/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3494598023/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (88017587/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-212944961/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1666225733/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (726335/262144) (728257/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2841/1024) (961/262144) (by norm_num) hx3
  have hc3r : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9320216203/10000000000) := cos_encl2 _ (2841/1024) (isub (-9346599049/10000000000) (-9320216203/10000000000) (imul_py (-1866687797/2000000000) (-9333376267/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-102813/78125000) (102813/78125000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1812025437/5000000000) := sin_encl2 _ (2841/1024) (iadd (3555595393/10000000000) (1812025437/5000000000) (imul_nn (28045399/78125000) (717967039/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-34215679/10000000000) (34215679/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9346599049/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9320216203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3555595393/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1812025437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-198949/400000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4938443827/10000000000) := imul_px (-198949/400000) (-4938443827/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (470995193/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1928512429/10000000000) := imul_nn (470995193/2500000000) (1928512429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1479126977/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1417740347/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (45105271/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (32785837/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (19817771039376064089/1024000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8253/16384) (8403/16384) hx4r (by norm_num)
  have hd4 := dtrig _ (1041/2048) (75/16384) (by norm_num) hx4
  have hc4r : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8758006737/10000000000) := cos_encl2 _ (1041/2048) (isub (217833927/250000000) (8758006737/10000000000) (imul_nn (545977259/625000000) (8735727673/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2784883/1250000000) (2784883/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2453462289/5000000000) := sin_encl2 _ (1041/2048) (iadd (603361951/1250000000) (2453462289/5000000000) (imul_nn (1216721149/2500000000) (486693559/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9997247/2500000000) (9997247/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (217833927/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8758006737/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (603361951/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2453462289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1954741991/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (30866069/78125000) := imul_nn (1954741991/5000000000) (30866069/78125000) hp4 hc4 (by norm_num)
  have hi4 : (16919669/78125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2213580907/10000000000) := imul_nn (16919669/78125000) (2213580907/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (486071401/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (506623297/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (586534679/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2475867603/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (46015439354376677697/2048000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897143/524288) (1902921/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3711/1024) (2889/524288) (by norm_num) hx5
  have hc5r : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8832999397/10000000000) := cos_encl2 _ (3711/1024) (isub (-888426247/1000000000) (-8832999397/10000000000) (imul_py (-442934909/500000000) (-8858563687/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2556429/1000000000) (2556429/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2295227117/5000000000) := sin_encl2 _ (3711/1024) (iadd (-37505227/80000000) (-2295227117/5000000000) (imul_py (-2319669511/5000000000) (-4639268587/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48814353/10000000000) (48814353/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-888426247/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8832999397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-37505227/80000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2295227117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3525817967/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3483501733/10000000000) := imul_px (-3525817967/10000000000) (-3483501733/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-372109119/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-905176971/5000000000) := imul_px (-372109119/2000000000) (-905176971/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-547730481/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-29699539/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (485593121/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (665513661/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (51228194984672616511/2048000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463231/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3159/512) (6401/1048576) (by norm_num) hx6
  have hc6r : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2485706219/2500000000) := cos_encl2 _ (3159/512) (isub (992884103/1000000000) (2485706219/2500000000) (imul_nn (2483935097/2500000000) (4967962759/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3449679/5000000000) (3449679/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133692447/1250000000) := sin_encl2 _ (3159/512) (iadd (-595433871/5000000000) (-133692447/1250000000) (imul_py (-1130214189/10000000000) (-1130193129/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-60653553/10000000000) (60653553/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (992884103/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2485706219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-595433871/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-133692447/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3523949287/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1776850663/5000000000) := imul_nn (3523949287/10000000000) (1776850663/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-212816193/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-47450191/1250000000) := imul_px (-212816193/5000000000) (-47450191/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (97139533/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1301658039/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11992147/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (285912133/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (133237/65536) (134091/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (4177/2048) (427/65536) (by norm_num) hx7
  have hc7r : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4459531693/10000000000) := cos_encl2 _ (4177/2048) (isub (-2287940661/5000000000) (-4459531693/10000000000) (imul_py (-903550891/2000000000) (-14117683/31250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-58126867/10000000000) (58126867/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8950752313/10000000000) := sin_encl2 _ (4177/2048) (iadd (8891692063/10000000000) (8950752313/10000000000) (imul_nn (4460563753/5000000000) (892131687/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29435443/10000000000) (29435443/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2287940661/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4459531693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8891692063/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8950752313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-374234469/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-36195683/250000000) := imul_px (-374234469/2500000000) (-36195683/250000000) hp7 hc7 (by norm_num)
  have hi7 : (2886768293/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2928117933/10000000000) := imul_nn (2886768293/10000000000) (2928117933/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (931550449/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (577744379/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (736682257/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1607015033/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2042997/524288) (2050443/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7995/2048) (3723/524288) (by norm_num) hx8
  have hc8r : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-448991201/625000000) := cos_encl2 _ (7995/2048) (isub (-1820527723/2500000000) (-448991201/625000000) (imul_py (-7233076237/10000000000) (-7232893871/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-9806931/2000000000) (9806931/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1370744571/2000000000) := sin_encl2 _ (7995/2048) (iadd (-6956621957/10000000000) (-1370744571/2000000000) (imul_py (-107894679/156250000) (-1726271339/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51362501/10000000000) (51362501/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1820527723/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-448991201/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6956621957/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1370744571/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2206410393/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-431805997/2000000000) := imul_px (-2206410393/10000000000) (-431805997/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2107790339/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2059811127/10000000000) := imul_px (-2107790339/10000000000) (-2059811127/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-159357493/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1003541227/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (838938689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1154218939/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (15705211972648276211/512000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5810681/1048576) (5826055/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2841/512) (7687/1048576) (by norm_num) hx9
  have hc9r : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1867935431/2500000000) := cos_encl2 _ (2841/512) (isub (7373292131/10000000000) (1867935431/2500000000) (imul_nn (18556043/25000000) (1484523331/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49125069/10000000000) (49125069/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-830813383/1250000000) := sin_encl2 _ (2841/512) (iadd (-6755515971/10000000000) (-830813383/1250000000) (imul_py (-6701101551/10000000000) (-1675230371/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2720721/500000000) (2720721/500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7373292131/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1867935431/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6755515971/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-830813383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (414018493/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2115817081/10000000000) := imul_nn (414018493/2000000000) (2115817081/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1912999219/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-933021773/5000000000) := imul_px (-1912999219/10000000000) (-933021773/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (795232521/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (556137927/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-107406053/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-711824607/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (6583321039376600801/204800000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (764613/1048576) (780603/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1509/2048) (7995/1048576) (by norm_num) hx10
  have hc10r : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1491469427/2000000000) := cos_encl2 _ (1509/2048) (isub (7354667019/10000000000) (1491469427/2000000000) (imul_nn (3702949719/5000000000) (1851528679/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-51232419/10000000000) (51232419/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1693951001/2500000000) := sin_encl2 _ (1509/2048) (iadd (3331335487/5000000000) (1693951001/2500000000) (imul_nn (6719139831/10000000000) (6719335147/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-56468857/10000000000) (56468857/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7354667019/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1491469427/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3331335487/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1693951001/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (388568661/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1987768803/10000000000) := imul_nn (388568661/2000000000) (1987768803/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1760042387/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (18061023/100000000) := imul_nn (1760042387/10000000000) (18061023/100000000) hp10 hs10 (by norm_num)
  have hS10 : (1369037913/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3100044657/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (685981857/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1094277693/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (544205/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4235/2048) (2125/262144) (by norm_num) hx11
  have hc11r : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939430929/2000000000) := cos_encl2 _ (4235/2048) (isub (-604976979/1250000000) (-939430929/2000000000) (imul_py (-596070447/1250000000) (-4768406901/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2226633/312500000) (2226633/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103558431/1250000000) := sin_encl2 _ (4235/2048) (iadd (8750868489/10000000000) (1103558431/1250000000) (imul_nn (8789523571/10000000000) (4394906183/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19327541/5000000000) (19327541/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-604976979/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-939430929/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8750868489/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1103558431/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1221354799/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-58715049/500000000) := imul_px (-1221354799/10000000000) (-58715049/500000000) hp11 hc11 (by norm_num)
  have hi11 : (273467509/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2227913511/10000000000) := imul_nn (273467509/1250000000) (2227913511/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1516721027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1925743677/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2873721929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (830547801/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (431351/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6723/2048) (1079/131072) (by norm_num) hx12
  have hc12r : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236084187/1250000000) := cos_encl2 _ (6723/2048) (isub (-991216661/1000000000) (-1236084187/1250000000) (imul_py (-9900587789/10000000000) (-9900252317/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-11578821/10000000000) (11578821/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331247979/2500000000) := sin_encl2 _ (6723/2048) (iadd (-1488045167/10000000000) (-331247979/2500000000) (imul_py (-351635593/2500000000) (-1406494711/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-16300559/2000000000) (16300559/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-991216661/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1236084187/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1488045167/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-331247979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-475896743/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2350910643/10000000000) := imul_px (-475896743/2000000000) (-2350910643/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-357215469/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-6300011/200000000) := imul_px (-357215469/10000000000) (-6300011/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-13480667/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-212583483/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (125825323/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1503595327/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (73334467079155986009/2048000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (575657/131072) (577879/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (2253/512) (1111/131072) (by norm_num) hx13
  have hc13r : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494415293/5000000000) := cos_encl2 _ (2253/512) (isub (-3150281681/10000000000) (-1494415293/5000000000) (imul_py (-306961127/1000000000) (-3069500997/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-80670411/10000000000) (80670411/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9490859823/10000000000) := sin_encl2 _ (2253/512) (iadd (-2385809837/2500000000) (-9490859823/10000000000) (imul_py (-2379305133/2500000000) (-9516878639/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-25409/9765625) (25409/9765625) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3150281681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1494415293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385809837/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9490859823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-722274787/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-678426057/10000000000) := imul_px (-722274787/10000000000) (-678426057/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2188007887/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-215430297/1000000000) := imul_px (-2188007887/10000000000) (-215430297/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-63401499/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1103593023/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (328498573/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (213221921/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp99 rp100 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (943166101387537789/25600000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689799/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11131/2048) (9273/1048576) (by norm_num) hx14
  have hc14r : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (835027869/1250000000) := cos_encl2 _ (11131/2048) (isub (1309461087/2000000000) (835027869/1250000000) (imul_nn (6613634881/10000000000) (3306946753/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33164723/5000000000) (33164723/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-186041119/250000000) := sin_encl2 _ (11131/2048) (iadd (-7558916953/10000000000) (-186041119/250000000) (imul_py (-3750213751/5000000000) (-7500134211/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-58489451/10000000000) (58489451/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1309461087/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (835027869/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7558916953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-186041119/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (88989153/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1467786989/10000000000) := imul_nn (88989153/625000000) (1467786989/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-83042737/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1618316227/10000000000) := imul_px (-83042737/500000000) (-1618316227/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-161211027/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (182096983/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1332356167/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-765428543/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp101 rp102 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (111279/1048576) (130385/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (59/512) (9553/1048576) (by norm_num) hx15
  have hc15r : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988830757/2000000000) := cos_encl2 _ (59/512) (isub (992279123/1000000000) (1988830757/2000000000) (imul_nn (4966633191/5000000000) (9933678633/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-654697/625000000) (654697/625000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310073853/2500000000) := sin_encl2 _ (59/512) (iadd (529623557/5000000000) (310073853/2500000000) (imul_nn (287436851/2500000000) (574897561/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-9050029/1000000000) (9050029/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (992279123/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1988830757/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (529623557/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (310073853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (414701683/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (420014737/2000000000) := imul_nn (414701683/2000000000) (420014737/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (55336189/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (130966989/5000000000) := imul_nn (55336189/2500000000) (130966989/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (478074347/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2464267651/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1111011411/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-100698913/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp103 rp104 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8253/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (1041/1024) (75/8192) (by norm_num) hx16
  have hc16r : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42723497/80000000) := cos_encl2 _ (1041/1024) (isub (5184517507/10000000000) (42723497/80000000) (imul_nn (5262367039/10000000000) (5262587593/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-19462383/2500000000) (19462383/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2137856303/2500000000) := sin_encl2 _ (1041/1024) (iadd (4227353993/5000000000) (2137856303/2500000000) (imul_nn (1700577683/2000000000) (8503244783/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-48180429/10000000000) (48180429/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184517507/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (42723497/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4227353993/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2137856303/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (104370129/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1086797909/10000000000) := imul_nn (104370129/1000000000) (1086797909/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (340405433/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1740245381/10000000000) := imul_nn (340405433/2000000000) (1740245381/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1477999339/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (88776639/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (295507877/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (38648463/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (20251100679971099029/512000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943865/1048576) (1963719/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (477/256) (9927/1048576) (by norm_num) hx17
  have hc17r : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-558509043/2000000000) := cos_encl2 _ (477/256) (isub (-1486987809/5000000000) (-558509043/2000000000) (imul_py (-2883325023/10000000000) (-288319581/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-18130119/2000000000) (18130119/2000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2400650071/2500000000) := sin_encl2 _ (477/256) (iadd (596723599/625000000) (2400650071/2500000000) (imul_nn (9574874383/10000000000) (1915060697/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-27296799/10000000000) (27296799/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1486987809/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-558509043/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (596723599/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2400650071/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-584508531/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-271404203/5000000000) := imul_px (-584508531/10000000000) (-271404203/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (463958949/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (471826479/2500000000) := imul_nn (463958949/2500000000) (471826479/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2371490147/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1504128577/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (48937031/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (781014183/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp107 rp108 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (10329827366247793673/256000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43441/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (2725/1024) (159/16384) (by norm_num) hx18
  have hc18r : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8822553903/10000000000) := cos_encl2 _ (2725/1024) (isub (-4456339097/5000000000) (-8822553903/10000000000) (imul_py (-221695621/250000000) (-8867407257/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-22426677/5000000000) (22426677/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2353964319/5000000000) := sin_encl2 _ (2725/1024) (iadd (4535593789/10000000000) (2353964319/5000000000) (imul_nn (577706549/1250000000) (924374007/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-86058603/10000000000) (86058603/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4456339097/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8822553903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4535593789/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2353964319/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-67805903/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1659165153/10000000000) := imul_px (-67805903/400000000) (-1659165153/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (42648077/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (895424881/10000000000) := imul_nn (42648077/500000000) (895424881/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (169085643/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1349092001/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (329981309/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4019481613/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp109 rp110 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (898219/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6997/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9597063251/10000000000) := cos_encl2 _ (6997/2048) (isub (-9651448129/10000000000) (-9597063251/10000000000) (imul_py (-962449293/1000000000) (-192480369/200000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-26955199/10000000000) (26955199/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-261891349/1000000000) := sin_encl2 _ (6997/2048) (iadd (-2810183147/10000000000) (-261891349/1000000000) (imul_py (-2714615233/10000000000) (-678620351/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47783957/5000000000) (47783957/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9651448129/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9597063251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2810183147/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-261891349/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1779543161/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-87463861/500000000) := imul_px (-1779543161/10000000000) (-87463861/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-103628847/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-119338739/2500000000) := imul_px (-103628847/2000000000) (-119338739/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1103200589/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-400185219/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (556333771/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3542126657/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp111 rp112 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2161239/524288) (2171817/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8463/2048) (5289/524288) (by norm_num) hx20
  have hc20r : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2698061843/5000000000) := cos_encl2 _ (8463/2048) (isub (-5565159559/10000000000) (-2698061843/5000000000) (imul_py (-685097633/1250000000) (-5480502181/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-16875699/2000000000) (16875699/2000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8308556029/10000000000) := sin_encl2 _ (8463/2048) (iadd (-1052445189/1250000000) (-8308556029/10000000000) (imul_py (-8364271573/10000000000) (-522740373/625000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55289939/10000000000) (55289939/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5565159559/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2698061843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052445189/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8308556029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-996327537/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-238706167/2500000000) := imul_px (-996327537/10000000000) (-238706167/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1507349591/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1470169091/10000000000) := imul_px (-1507349591/10000000000) (-1470169091/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1049764063/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1355009887/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (39822477/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1035978783/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp113 rp114 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (87045941016923454271/2048000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5037133/1048576) (5058483/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9859/2048) (10675/1048576) (by norm_num) hx21
  have hc21r : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115292819/10000000000) := cos_encl2 _ (9859/2048) (isub (456340143/5000000000) (1115292819/10000000000) (imul_nn (506980139/5000000000) (1014012827/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-12659999/1250000000) (12659999/1250000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9937617389/10000000000) := sin_encl2 _ (9859/2048) (iadd (-1244847399/1250000000) (-9937617389/10000000000) (imul_py (-9948456061/10000000000) (-248698513/250000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-10323131/10000000000) (10323131/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (456340143/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1115292819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1244847399/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9937617389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (19625481/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (194153913/10000000000) := imul_nn (19625481/1250000000) (194153913/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-346731533/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-854759439/5000000000) := imul_px (-346731533/2000000000) (-854759439/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-971262139/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-580427987/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-459338401/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (11326209/312500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp115 rp116 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718037/1048576) (5739499/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11189/2048) (10731/1048576) (by norm_num) hx22
  have hc22r : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (13796877/20000000) := cos_encl2 _ (11189/2048) (isub (1349691809/2000000000) (13796877/20000000) (imul_nn (1705817527/2500000000) (6823627437/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-74811063/10000000000) (74811063/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7239922403/10000000000) := sin_encl2 _ (11189/2048) (iadd (-3689984783/5000000000) (-7239922403/10000000000) (imul_py (-7310137387/10000000000) (-3654877291/5000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-69832179/10000000000) (69832179/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1349691809/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (13796877/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3689984783/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7239922403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (882889/7812500) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (233849737/2000000000) := imul_nn (882889/7812500) (233849737/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1250865643/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-242479689/2000000000) := imul_px (-1250865643/10000000000) (-242479689/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-406213179/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (8392711/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-427551011/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-849959757/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp117 rp118 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3184261/524288) (3195259/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3115/512) (5499/524288) (by norm_num) hx23
  have hc23r : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491150273/500000000) := cos_encl2 _ (3115/512) (isub (9780955677/10000000000) (491150273/500000000) (imul_nn (1225213873/1250000000) (9802250153/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-20755307/10000000000) (20755307/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1875941429/10000000000) := sin_encl2 _ (3115/512) (iadd (-2081672279/10000000000) (-1875941429/10000000000) (imul_py (-989430639/5000000000) (-197875243/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-102811001/10000000000) (102811001/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9780955677/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (491150273/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2081672279/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1875941429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1596364103/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1622987041/10000000000) := imul_nn (1596364103/10000000000) (1622987041/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-343940269/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-76543787/2500000000) := imul_px (-343940269/10000000000) (-76543787/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (156787549/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (203922469/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2054144313/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-231226981/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2705061/16777216) := rpow_mid 24 (by norm_num) rp119 rp120 h1 h2
  have hx24r : (90863737063451105591/2048000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181813281580426959187/4096000000000000000) := imul_nn (90863737063451105591/2048000000000000000) (181813281580426959187/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (402987/1048576) (425429/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (809/2048) (11221/1048576) (by norm_num) hx24
  have hc24r : (9188181057/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (927107143/1000000000) := cos_encl2 _ (809/2048) (isub (9188181057/10000000000) (927107143/1000000000) (imul_nn (4614681001/5000000000) (1845978097/2000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-8236189/2000000000) (8236189/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1874635551/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (986758219/2500000000) := sin_encl2 _ (809/2048) (iadd (1874635551/5000000000) (986758219/2500000000) (imul_nn (3848041817/10000000000) (3848262161/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19754143/2000000000) (19754143/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9188181057/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (927107143/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1874635551/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (986758219/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (365792321/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (747406893/5000000000) := imul_nn (365792321/2500000000) (747406893/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (149262903/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (636396689/10000000000) := imul_nn (149262903/2500000000) (636396689/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2247107029/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1563096769/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1457092701/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-64967277/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1331074593/10000000000) (-947998277/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-20351273519/10000000000) (-7255778971/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (1097376963/312500000) (2242220679/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (839607169/625000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (1729484601/625000000) := iadd (839607169/625000000) (1729484601/625000000) (iadd (-1355146757/625000000) (-256368039/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31370623567/10000000000) (43663673369/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (219264559/10000000000) (9693793/156250000) hM hI24 (by norm_num)
  have f3 := icmul (447788709/312500000) (1909190067/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (15476700279/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (14557585061/5000000000) := isub (15476700279/10000000000) (14557585061/5000000000) (isub (6150044163/2000000000) (4344440881/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-636463683/10000000000) (-617274541/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (833510871/1000000000) (4444289329/5000000000) hT hi24 (by norm_num)
  have hY := iadd (7698645027/10000000000) (8271304117/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20426500487/10000000000) (1043906273/500000000) hT hr24 (by norm_num)
  have v2 := imul_py (-135482889/5000000000) (-62970287/2500000000) hM hi24 (by norm_num)
  have hYI := isub (4135676327/2000000000) (10574545619/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976621947587/5000000000) (-1951363909243/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (20722541809/10000000000) (21823501587/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-291973590193/10000000000) (-285517573391/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (1237242699/10000000000) (43401263/312500000) hwi hi24 (by norm_num)
  have hZ := iadd (-145368173747/5000000000) (-11365149319/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1516029333/5000000000) (25485993/78125000) hwi hr24 (by norm_num)
  have g4 := imul_py (-12430379477/1000000000) (-116506496761/10000000000) hw hi24 (by norm_num)
  have hZI := isub (119538555427/10000000000) (63783000937/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4144280719/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (22835873003/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (332326193/625000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (4804729203/2500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4144280719/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (332326193/625000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (147/256) (37/64) (57209/4096) (2705061/16777216) (4144280719/5000000000) (332326193/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1628626113/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1622186907/2500000000) := imul_px (-1628626113/2500000000) (-1622186907/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-34778357/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-851767469/5000000000) := imul_px (-34778357/200000000) (-851767469/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (871373887/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (877813093/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-34778357/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-851767469/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5009053417/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-497351917/1000000000) := imul_px (-5009053417/10000000000) (-497351917/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (927597707/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1900682687/10000000000) := imul_nn (927597707/5000000000) (1900682687/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1523557869/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-731133399/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (29069391/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (197147749/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt123.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (488714709/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1976058411/5000000000) := imul_nn (488714709/1250000000) (1976058411/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (553382517/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (18101413/80000000) := imul_nn (553382517/2500000000) (18101413/80000000) hp4 hs4 (by norm_num)
  have hS4 : (2386159803/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (311231253/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (145612977/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1229912187/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-352790371/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1742768261/5000000000) := imul_px (-352790371/1000000000) (-1742768261/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-477398869/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-116250493/625000000) := imul_px (-477398869/2500000000) (-116250493/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1141743907/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-497843249/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (105053039/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (299908243/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3553629613/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (223943481/625000000) := imul_nn (3553629613/10000000000) (223943481/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-384983921/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-67768811/2000000000) := imul_px (-384983921/10000000000) (-67768811/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1205942853/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1293704599/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7045647/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (260972431/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-96579003/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-374027861/2500000000) := imul_px (-96579003/625000000) (-374027861/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1444826739/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (183216511/625000000) := imul_nn (1444826739/5000000000) (183216511/625000000) hp7 hs7 (by norm_num)
  have hS7 : (433310829/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (545648877/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2924881713/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3192436607/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1097233189/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-107332361/500000000) := imul_px (-1097233189/5000000000) (-107332361/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2155768113/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2107716573/10000000000) := imul_px (-2155768113/10000000000) (-2107716573/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-16598059/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-527674733/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (60087/781250) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (542360017/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (264315343/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2161012979/10000000000) := imul_nn (264315343/1250000000) (2161012979/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-189980701/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-370330079/2000000000) := imul_px (-189980701/1000000000) (-370330079/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (98334753/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1105663513/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-113069341/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-766930361/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (966435439/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (494584657/2500000000) := imul_nn (966435439/5000000000) (494584657/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1805864703/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (926057923/5000000000) := imul_nn (1805864703/10000000000) (926057923/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1359774451/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3084002141/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (675171293/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (217037097/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt130.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1267125733/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-122041617/1000000000) := imul_px (-1267125733/10000000000) (-122041617/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1094602023/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (139355243/625000000) := imul_nn (1094602023/5000000000) (139355243/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1452423169/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1863585971/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2864375339/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3314869373/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt131.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-599319889/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-591925213/2500000000) := imul_px (-599319889/2500000000) (-591925213/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-399739549/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-177955201/5000000000) := imul_px (-399739549/10000000000) (-177955201/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-944856387/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-504114881/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (246463579/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2958958971/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-692283539/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-647367299/10000000000) := imul_px (-692283539/10000000000) (-647367299/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2221669239/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1093947897/5000000000) := imul_px (-2221669239/10000000000) (-1093947897/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-818569963/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-57574109/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (242966551/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (771063177/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt133.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt133.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt133.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt133.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (183463831/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (302329103/2000000000) := imul_nn (183463831/1250000000) (302329103/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1652109089/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-201147639/1250000000) := imul_px (-1652109089/10000000000) (-201147639/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-84714639/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (72032667/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-704571269/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-167623587/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (418105557/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2117935921/10000000000) := imul_nn (418105557/2000000000) (2117935921/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (52379007/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (302639109/10000000000) := imul_nn (52379007/2000000000) (302639109/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1921098507/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (309762407/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1147247503/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-267739413/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (204617599/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1067401807/10000000000) := imul_nn (204617599/2000000000) (1067401807/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (217461363/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1778397697/10000000000) := imul_nn (217461363/1250000000) (1778397697/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1472093251/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3545501063/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (592443401/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1242918871/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt136.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt136.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt136.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt136.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-488973/7812500) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-291999263/5000000000) := imul_px (-488973/7812500) (-291999263/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (58293661/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (948804769/5000000000) := imul_nn (58293661/312500000) (948804769/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1159150531/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2961502537/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2457840553/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3140528409/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt137.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt137.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt137.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt137.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1730706373/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-67789639/400000000) := imul_px (-1730706373/10000000000) (-67789639/400000000) hp18 hc18 (by norm_num)
  have hi18 : (830196431/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (436563853/5000000000) := imul_nn (830196431/10000000000) (436563853/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (587594689/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (633380781/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (411004623/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (802731223/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt138.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt138.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt138.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt138.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1790463003/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-879682471/5000000000) := imul_px (-1790463003/10000000000) (-879682471/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-22320139/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-10335967/200000000) := imul_px (-22320139/400000000) (-10335967/200000000) hp19 hs19 (by norm_num)
  have hS19 : (-601434157/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-24630169/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2730033509/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (699371553/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt139.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt139.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt139.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt139.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-977504963/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-935915443/10000000000) := imul_px (-977504963/10000000000) (-935915443/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1544216591/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1507257663/10000000000) := imul_px (-1544216591/10000000000) (-1507257663/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2180373277/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1428518823/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (592908459/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (994800051/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt140.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt140.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt140.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt140.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (48409743/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (231397739/10000000000) := imul_nn (48409743/2500000000) (231397739/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-875408971/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1725749047/10000000000) := imul_px (-875408971/5000000000) (-1725749047/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-397346861/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-299280271/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-8828141/156250000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (52770211/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt141.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt141.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt141.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt141.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1169170407/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (302184773/2500000000) := imul_nn (1169170407/10000000000) (302184773/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1242115429/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1202829791/10000000000) := imul_px (-1242115429/10000000000) (-1202829791/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-408781949/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (1452251/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1807116453/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-58686171/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt142.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt142.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt142.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt142.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1622890771/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1649223489/10000000000) := imul_nn (1622890771/10000000000) (1649223489/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-156903737/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-55151027/2000000000) := imul_px (-156903737/5000000000) (-55151027/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (805326873/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1660841497/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2120923927/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1214733871/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (181813281580321580209/4096000000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (106263/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (213/512) (2793/262144) (by norm_num) hx24
  have hc24r : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9190120259/10000000000) := cos_encl2 _ (213/512) (isub (9103487743/10000000000) (9190120259/10000000000) (imul_nn (9146544413/10000000000) (9147063589/10000000000) pt143.1 hd24.1 (by norm_num)) (imul_px (-4305667/1000000000) (4305667/1000000000) pt143.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (41386483/100000000) := sin_encl2 _ (213/512) (iadd (246469067/625000000) (41386483/100000000) (imul_nn (4040961999/10000000000) (4041191373/10000000000) pt143.2 hd24.1 (by norm_num)) (imul_px (-97456927/10000000000) (97456927/10000000000) pt143.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9190120259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (41386483/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (29355817/200000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (300054303/2000000000) := imul_nn (29355817/200000000) (300054303/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (63582671/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (337813651/5000000000) := imul_nn (63582671/1000000000) (337813651/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2273117723/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (790278253/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1485097217/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-539106569/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2675825/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (23018583383103856063/512000000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1022943/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (505/512) (11297/1048576) (by norm_num) hx25
  have hc25r : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2803706149/5000000000) := cos_encl2 _ (505/512) (isub (2713693119/5000000000) (2803706149/5000000000) (imul_nn (5517239159/10000000000) (5517559377/10000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-89852921/10000000000) (89852921/10000000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8399500569/10000000000) := sin_encl2 _ (505/512) (iadd (8280127941/10000000000) (8399500569/10000000000) (imul_nn (8339572243/10000000000) (8340056267/10000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-29722151/5000000000) (29722151/5000000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2803706149/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8399500569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (854804753/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (55895947/625000000) := imul_nn (854804753/10000000000) (55895947/625000000) hp25 hc25 (by norm_num)
  have hi25 : (652053531/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (669824887/5000000000) := imul_nn (652053531/5000000000) (669824887/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (781980619/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1013862041/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-36198031/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (160108641/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (645885/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (654159/4194304) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (186392444843616901233/4096000000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597193/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1571/1024) (11511/1048576) (by norm_num) hx26
  have hc26r : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (11894711/250000000) := cos_encl2 _ (1571/1024) (isub (32044831/1250000000) (11894711/250000000) (imul_nn (183031257/5000000000) (183042287/5000000000) pt145.1 hd26.1 (by norm_num)) (imul_px (-54851933/5000000000) (54851933/5000000000) pt145.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998657821/5000000000) := sin_encl2 _ (1571/1024) (iadd (4994337961/5000000000) (4998657821/5000000000) (imul_nn (4996347353/5000000000) (4996648429/5000000000) pt145.2 hd26.1 (by norm_num)) (imul_px (-125587/312500000) (125587/312500000) pt145.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (11894711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998657821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (986923/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (74205707/10000000000) := imul_nn (986923/250000000) (74205707/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1538166033/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1559217931/10000000000) := imul_nn (1538166033/10000000000) (1559217931/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (791849849/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4129653871/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (678587939/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (147485071/625000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1264077/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1280459/8388608) := rpow_mid 27 (by norm_num) rp147 rp148 h1 h2
  have hx27r : (23568941408398449407/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (47160129715668821761/1024000000000000000) := imul_nn (23568941408398449407/512000000000000000) (47160129715668821761/1024000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1075063/524288) (1086601/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (2111/1024) (5769/524288) (by norm_num) hx27
  have hc27r : (-4809722941/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1153834527/2500000000) := cos_encl2 _ (2111/1024) (isub (-4809722941/10000000000) (-1153834527/2500000000) (imul_py (-2356336587/5000000000) (-37699103/80000000) pt146.1 hd27.1 (by norm_num)) (imul_px (-97049767/10000000000) (97049767/10000000000) pt146.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1753502893/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2217940039/2500000000) := sin_encl2 _ (2111/1024) (iadd (1753502893/2000000000) (2217940039/2500000000) (imul_nn (4409685169/5000000000) (8819904283/10000000000) pt146.2 hd27.1 (by norm_num)) (imul_nx (-51855873/10000000000) (51855873/10000000000) pt146.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4809722941/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1153834527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1753502893/2000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2217940039/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-183542163/2500000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-173871003/2500000000) := imul_px (-183542163/2500000000) (-173871003/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (1321174309/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (677104303/5000000000) := imul_nn (1321174309/10000000000) (677104303/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (304153843/1250000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3434169859/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2678350187/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1856984871/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1237953/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2508349/16777216) := rpow_mid 28 (by norm_num) rp150 rp151 h1 h2
  have hx28r : (95316043911279562961/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (5960064292013734017/128000000000000000) := imul_nn (95316043911279562961/2048000000000000000) (5960064292013734017/128000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (670757/262144) (676571/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5263/2048) (2907/262144) (by norm_num) hx28
  have hc28r : (-529341257/625000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13045203/15625000) := cos_encl2 _ (5263/2048) (isub (-529341257/625000000) (-13045203/15625000) (imul_py (-8409453551/10000000000) (-8408936481/10000000000) pt149.1 hd28.1 (by norm_num)) (imul_px (-60006561/10000000000) (60006561/10000000000) pt149.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (531761263/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1376113919/2500000000) := sin_encl2 _ (5263/2048) (iadd (531761263/1000000000) (1376113919/2500000000) (imul_nn (2705433897/5000000000) (10568751/19531250) pt149.2 hd28.1 (by norm_num)) (imul_nx (-23313791/2500000000) (23313791/2500000000) pt149.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-529341257/625000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-13045203/15625000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (531761263/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1376113919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1266262639/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1232097487/10000000000) := imul_px (-1266262639/10000000000) (-1232097487/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (78474933/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (411483523/5000000000) := imul_nn (78474933/1000000000) (411483523/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (233393621/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (550518093/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3463099517/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1134234197/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (606629/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2458649/16777216) := rpow_mid 29 (by norm_num) rp153 rp154 h1 h2
  have hx29r : (24079953392205258919/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (385461088250314791/8192000000000000) := imul_nn (24079953392205258919/512000000000000000) (385461088250314791/8192000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1598479/524288) (1610225/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6267/2048) (5873/524288) (by norm_num) hx29
  have hc29r : (-997590261/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957030857/10000000000) := cos_encl2 _ (6267/2048) (isub (-997590261/1000000000) (-9957030857/10000000000) (imul_py (-2491694849/2500000000) (-9966154071/10000000000) pt152.1 hd29.1 (by norm_num)) (imul_px (-4561607/5000000000) (4561607/5000000000) pt152.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (87842497/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (463041991/5000000000) := sin_encl2 _ (6267/2048) (iadd (87842497/1250000000) (463041991/5000000000) (imul_nn (814386429/10000000000) (814437529/10000000000) pt152.2 hd29.1 (by norm_num)) (imul_nx (-111646453/10000000000) (111646453/10000000000) pt152.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-997590261/1000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9957030857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (87842497/1250000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (463041991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-292387521/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-288020309/2000000000) := imul_px (-292387521/2000000000) (-288020309/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (12704803/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (135714737/10000000000) := imul_nn (12704803/1250000000) (135714737/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-589939/20000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (761970827/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3564737941/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (186906061/400000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-16370467/500000000) (31686177/2500000000) hM hS29 (by norm_num)
  have e2 := imul_nn (49788841031/10000000000) (127527181/19531250) hT hI29 (by norm_num)
  have e3 := icmul (-8479238109/2000000000) (-8352588961/2000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (3532620573/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (946308663/400000000) := iadd (3532620573/5000000000) (946308663/400000000) (iadd (49461431691/10000000000) (3271033069/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1030448871/2500000000) (10647500551/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2007779953/10000000000) (-94862411/625000000) hM hI29 (by norm_num)
  have f3 := icmul (368439287/1250000000) (3935727373/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-6539724281/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (151683847/156250000) := isub (-6539724281/10000000000) (151683847/156250000) (isub (-650999227/2500000000) (1581910063/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (122633647/2000000000) (125635263/2000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (354897009/2500000000) (1896427903/10000000000) hT hi29 (by norm_num)
  have hY := iadd (2032756271/10000000000) (1262302109/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2553572411/1250000000) (-4022791469/2000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-58314927/10000000000) (-8655147/2000000000) hM hi29 (by norm_num)
  have hYI := isub (-20385303553/10000000000) (-10027821209/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977545742989/5000000000) (-488302657753/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4910287857/2500000000) (20742111207/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (281282164743/10000000000) (285822176457/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (199629567/10000000000) (281501017/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (28148179431/1000000000) (143051838737/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3032367239/10000000000) (-2828525251/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-6633368171/2500000000) (-19852125027/10000000000) hw hi29 (by norm_num)
  have hZI := isub (4204939447/2500000000) (23704947433/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6611794767/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (4692695089/2000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (707285913/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (19968535651/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6611794767/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (707285913/2000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (73/128) (147/256) (14309/1024) (2458649/16777216) (6611794767/10000000000) (707285913/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (19827128526300315963/2048000000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3568045/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1741/512) (2477/1048576) (by norm_num) hx2
  have hc2r : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2415227641/2500000000) := cos_encl2 _ (1741/512) (isub (-386921137/400000000) (-2415227641/2500000000) (imul_py (-9666982981/10000000000) (-1208369501/1250000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-1511361/2500000000) (1511361/2500000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-634086099/2500000000) := sin_encl2 _ (1741/512) (iadd (-322752903/1250000000) (-634086099/2500000000) (imul_py (-2559187381/10000000000) (-2559180239/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-22835843/10000000000) (22835843/10000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-386921137/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2415227641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-322752903/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-634086099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6496889469/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6471202507/10000000000) := imul_px (-6496889469/10000000000) (-6471202507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1734215879/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-849464349/5000000000) := imul_px (-1734215879/10000000000) (-849464349/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3503110531/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3528797493/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1734215879/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-849464349/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (31425255211180293101/2048000000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1456467/524288) (1460397/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5697/2048) (1965/524288) (by norm_num) hx3
  have hc3r : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-934621749/1000000000) := cos_encl2 _ (5697/2048) (isub (-4686339533/5000000000) (-934621749/1000000000) (imul_py (-9359481147/10000000000) (-9359415409/10000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-13197919/10000000000) (13197919/10000000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1778229073/5000000000) := sin_encl2 _ (5697/2048) (iadd (1743137931/5000000000) (1778229073/5000000000) (imul_nn (3521354637/10000000000) (3521379371/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-1403151/400000000) (1403151/400000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4686339533/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-934621749/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1743137931/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1778229073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1246900823/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1238055241/2500000000) := imul_px (-1246900823/2500000000) (-1238055241/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (230906359/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (236567931/1250000000) := imul_nn (230906359/1250000000) (236567931/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1484492761/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1423423471/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (113034993/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (774459/40000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (39654257052627234111/2048000000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537785/1048576) (547655/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (265/512) (4935/1048576) (by norm_num) hx4
  have hc4r : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8713486247/10000000000) := cos_encl2 _ (265/512) (isub (8666817807/10000000000) (8713486247/10000000000) (imul_nn (271565747/312500000) (173804003/200000000) pt123.1 hd4.1 (by norm_num)) (imul_px (-23286097/10000000000) (23286097/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4988668741/10000000000) := sin_encl2 _ (265/512) (iadd (39254521/80000000) (4988668741/10000000000) (imul_nn (2473857267/5000000000) (1236942333/2500000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-40899409/10000000000) (40899409/10000000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8666817807/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8713486247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (39254521/80000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4988668741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (31108823/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3930773029/10000000000) := imul_nn (31108823/80000000) (3930773029/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2201575691/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2250456819/10000000000) := imul_nn (2201575691/10000000000) (2250456819/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1202055057/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1253674779/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (578652671/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2444071569/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (92074333532389050903/4096000000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1902845/524288) (1908483/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1861/512) (2819/524288) (by norm_num) hx5
  have hc5r : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4391384477/5000000000) := cos_encl2 _ (1861/512) (isub (-8833806461/10000000000) (-4391384477/5000000000) (imul_py (-8808351371/10000000000) (-2202056011/2500000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-2545509/1000000000) (2545509/1000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1171700499/2500000000) := sin_encl2 _ (1861/512) (iadd (-4781592197/10000000000) (-1171700499/2500000000) (imul_py (-2367115657/5000000000) (-4734162879/10000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-47360883/10000000000) (47360883/10000000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8833806461/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4391384477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4781592197/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1171700499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3505793941/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-865923043/2500000000) := imul_px (-3505793941/10000000000) (-865923043/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-948813913/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-369670191/2000000000) := imul_px (-948813913/5000000000) (-369670191/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1101683827/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-478171307/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (208491429/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (297860307/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (102504767475014365289/4096000000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3244419/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12661/2048) (3203/524288) (by norm_num) hx6
  have hc6r : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9955144733/10000000000) := cos_encl2 _ (12661/2048) (isub (2485658131/2500000000) (9955144733/10000000000) (imul_nn (9948795797/10000000000) (497449073/500000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-6163273/10000000000) (6163273/10000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23701133/250000000) := sin_encl2 _ (12661/2048) (iadd (-534812767/5000000000) (-23701133/250000000) (imul_py (-1008844841/10000000000) (-1008826013/10000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-60780693/10000000000) (60780693/10000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2485658131/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9955144733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-534812767/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-23701133/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3528844171/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3558104611/10000000000) := imul_nn (3528844171/10000000000) (3558104611/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-191149383/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-13459229/400000000) := imul_px (-191149383/5000000000) (-13459229/400000000) hp6 hs6 (by norm_num)
  have hS6 : (303395043/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2601761997/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (8671023/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (259239889/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (111323573717251968211/4096000000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072585/524288) (1079351/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4203/2048) (3383/524288) (by norm_num) hx7
  have hc7r : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4573359231/10000000000) := cos_encl2 _ (4203/2048) (isub (-1171959221/2500000000) (-4573359231/10000000000) (imul_py (-2315323129/5000000000) (-4630549857/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-28595313/5000000000) (28595313/5000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1111640589/1250000000) := sin_encl2 _ (4203/2048) (iadd (2208295287/2500000000) (1111640589/1250000000) (imul_nn (8863060673/10000000000) (8863245187/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-1195181/400000000) (1195181/400000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1171959221/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4573359231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2208295287/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1111640589/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1533562629/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1484782461/10000000000) := imul_px (-1533562629/10000000000) (-1484782461/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (573554439/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (36365823/125000000) := imul_nn (573554439/2000000000) (36365823/125000000) hp7 hs7 (by norm_num)
  have hS7 : (178719543/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (69811221/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2902456287/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3168505729/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (118962771157908247309/4096000000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4115699/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1003/256) (7411/1048576) (by norm_num) hx8
  have hc8r : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1771218371/2500000000) := cos_encl2 _ (1003/256) (isub (-1436819589/2000000000) (-1771218371/2500000000) (imul_py (-1783643703/2500000000) (-7134396617/10000000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-49523133/10000000000) (49523133/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1391277069/2000000000) := sin_encl2 _ (1003/256) (iadd (-7057410143/10000000000) (-1391277069/2000000000) (imul_py (-218968289/312500000) (-10948141/15625000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-10084979/2000000000) (10084979/2000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1436819589/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1771218371/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057410143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1391277069/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2176713401/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-212928091/1000000000) := imul_px (-2176713401/10000000000) (-212928091/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2138328201/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2090665211/10000000000) := imul_px (-2138328201/10000000000) (-2090665211/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-641557843/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-506150687/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (382064043/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (538920259/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (31425255211193565589/1024000000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5825367/1048576) (5841065/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11393/2048) (7849/1048576) (by norm_num) hx9
  have hc9r : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566126587/10000000000) := cos_encl2 _ (11393/2048) (isub (18667947/25000000) (7566126587/10000000000) (imul_nn (37582737/50000000) (7516757987/10000000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-246843/50000000) (246843/50000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-817359651/1250000000) := sin_encl2 _ (11393/2048) (iadd (-6651593707/10000000000) (-817359651/1250000000) (imul_py (-1648831961/2500000000) (-6595143071/10000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-56265863/10000000000) (56265863/10000000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (18667947/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566126587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6651593707/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-817359651/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (419290333/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1071272299/5000000000) := imul_nn (419290333/2000000000) (1071272299/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-94178547/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1835825869/10000000000) := imul_px (-94178547/500000000) (-1835825869/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (813335979/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (141280403/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-559721427/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-757985351/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (13172859058504282999/409600000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (780505/1048576) (796455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (385/512) (7975/1048576) (by norm_num) hx10
  have hc10r : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7355512471/10000000000) := cos_encl2 _ (385/512) (isub (3625699631/5000000000) (7355512471/10000000000) (imul_nn (912918781/1250000000) (1460712297/2000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-25975493/5000000000) (25975493/5000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6886213011/10000000000) := sin_encl2 _ (385/512) (iadd (423432513/625000000) (6886213011/10000000000) (imul_nn (683046783/1000000000) (6830665389/10000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-27773811/5000000000) (27773811/5000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3625699631/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7355512471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (423432513/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6886213011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (191556361/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1960624597/10000000000) := imul_nn (191556361/1000000000) (1960624597/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (178969467/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1835532013/10000000000) := imul_nn (178969467/1000000000) (1835532013/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2728899589/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3090867821/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (83781477/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (538773331/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (68590595330734200853/2048000000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1096507/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4267/2048) (4155/524288) (by norm_num) hx11
  have hc11r : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4836102079/10000000000) := cos_encl2 _ (4267/2048) (isub (-4974377313/10000000000) (-4836102079/10000000000) (imul_py (-2452658359/5000000000) (-2452581337/5000000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-13812119/2000000000) (13812119/2000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8753108439/10000000000) := sin_encl2 _ (4267/2048) (iadd (67774103/78125000) (8753108439/10000000000) (imul_nn (544622499/625000000) (8714233639/10000000000) pt130.2 hd11.1 (by norm_num)) (imul_nx (-97187/25000000) (97187/25000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4974377313/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4836102079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (67774103/78125000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8753108439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1255312147/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-604519101/5000000000) := imul_px (-1255312147/10000000000) (-604519101/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2168794047/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (27611203/125000000) := imul_nn (2168794047/10000000000) (27611203/125000000) hp11 hs11 (by norm_num)
  have hS11 : (736793721/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1881829619/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2839045863/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1643221451/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (142159024527668087167/4096000000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450237/1048576) (3467907/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1689/512) (8835/1048576) (by norm_num) hx12
  have hc12r : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9863095227/10000000000) := cos_encl2 _ (1689/512) (isub (-9889833189/10000000000) (-9863095227/10000000000) (imul_py (-9876639501/10000000000) (-1975257783/2000000000) pt131.1 hd12.1 (by norm_num)) (imul_nx (-1649211/1250000000) (1649211/1250000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-741305261/5000000000) := sin_encl2 _ (1689/512) (iadd (-1649101559/10000000000) (-741305261/5000000000) (imul_py (-1565883833/10000000000) (-195728531/1250000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-41608863/5000000000) (41608863/5000000000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9889833189/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9863095227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1649101559/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-741305261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-296765303/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-586207431/2500000000) := imul_px (-296765303/1250000000) (-586207431/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-395878163/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-176236219/5000000000) := imul_px (-395878163/10000000000) (-176236219/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-450267491/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-92600021/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (24431677/100000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (91686577/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (146738187790963408191/4096000000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4641143/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9047/2048) (9079/1048576) (by norm_num) hx13
  have hc13r : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282356803/1000000000) := cos_encl2 _ (9047/2048) (isub (-1494684637/5000000000) (-282356803/1000000000) (imul_py (-2906523127/10000000000) (-2906414177/10000000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-82846147/10000000000) (82846147/10000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542762851/10000000000) := sin_encl2 _ (9047/2048) (iadd (-2398363311/2500000000) (-9542762851/10000000000) (imul_py (-9568287377/10000000000) (-4783964359/5000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-25165867/10000000000) (25165867/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494684637/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-282356803/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2398363311/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542762851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-42836369/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-128182717/2000000000) := imul_px (-42836369/625000000) (-128182717/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1099760291/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2166084289/10000000000) := imul_px (-1099760291/5000000000) (-2166084289/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-792958443/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-110391369/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (121823559/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (30715447/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp99 rp100 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (1887222884623820411/51200000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854167/524288) (2863337/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11167/2048) (4585/524288) (by norm_num) hx14
  have hc14r : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3404637137/5000000000) := cos_encl2 _ (11167/2048) (isub (1669971143/2500000000) (3404637137/5000000000) (imul_nn (3372225233/5000000000) (337235419/500000000) pt133.1 hd14.1 (by norm_num)) (imul_nx (-32282947/5000000000) (32282947/5000000000) pt133.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323748789/10000000000) := sin_encl2 _ (11167/2048) (iadd (-7441998671/10000000000) (-7323748789/10000000000) (imul_py (-7383014891/10000000000) (-7382732569/10000000000) pt133.2 hd14.1 (by norm_num)) (imul_px (-2949189/500000000) (2949189/500000000) pt133.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1669971143/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3404637137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441998671/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323748789/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (363164527/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (374035577/2500000000) := imul_nn (363164527/2500000000) (374035577/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-408791327/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-19908471/125000000) := imul_px (-408791327/2500000000) (-19908471/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-66629389/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (196114309/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-139151819/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-164958301/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp101 rp102 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (154924843954802612639/4096000000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (149181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (273/2048) (9405/1048576) (by norm_num) hx15
  have hc15r : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (992320677/1000000000) := cos_encl2 _ (273/2048) (isub (1979793307/2000000000) (992320677/1000000000) (imul_nn (1982177463/2000000000) (991128599/1000000000) pt134.1 hd15.1 (by norm_num)) (imul_px (-596039/500000000) (596039/500000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1417960961/10000000000) := sin_encl2 _ (273/2048) (iadd (248022553/2000000000) (1417960961/10000000000) (imul_nn (332252533/2500000000) (664531797/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-88897367/10000000000) (88897367/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979793307/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (992320677/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (248022553/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1417960961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1034264953/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2095649953/10000000000) := imul_nn (1034264953/5000000000) (2095649953/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (259139207/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (299454591/10000000000) := imul_nn (259139207/10000000000) (299454591/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (241908891/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2487878571/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1132378983/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-262668457/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp103 rp104 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (79308514105280955989/2048000000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (268777/262144) (273687/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (2119/2048) (2455/262144) (by norm_num) hx16
  have hc16r : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5188624991/10000000000) := cos_encl2 _ (2119/2048) (isub (5027379119/10000000000) (5188624991/10000000000) (imul_nn (5107890053/10000000000) (5108114057/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-40255467/5000000000) (40255467/5000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161191473/2500000000) := sin_encl2 _ (2119/2048) (iadd (8548713083/10000000000) (2161191473/2500000000) (imul_nn (8596550989/10000000000) (4298463993/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-23918953/5000000000) (23918953/5000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5027379119/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5188624991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8548713083/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2161191473/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1012067577/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1055903601/10000000000) := imul_nn (1012067577/10000000000) (1055903601/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1720951441/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1759240541/10000000000) := imul_nn (1720951441/10000000000) (1759240541/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (589467741/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (885945543/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (294286229/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1233903627/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (40521325550014571171/1024000000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1963449/1048576) (1983047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1927/1024) (9799/1048576) (by norm_num) hx17
  have hc17r : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-297138523/1000000000) := cos_encl2 _ (1927/1024) (isub (-787362921/2500000000) (-297138523/1000000000) (imul_py (-765121319/2500000000) (-1530175819/5000000000) pt136.1 hd17.1 (by norm_num)) (imul_px (-11120801/1250000000) (11120801/1250000000) pt136.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774379767/5000000000) := sin_encl2 _ (1927/1024) (iadd (9491143029/10000000000) (4774379767/5000000000) (imul_nn (1189967929/1250000000) (9520159131/10000000000) pt136.2 hd17.1 (by norm_num)) (imul_nx (-28600403/10000000000) (28600403/10000000000) pt136.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-787362921/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-297138523/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9491143029/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774379767/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-123799359/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-57757091/1000000000) := imul_px (-123799359/2000000000) (-57757091/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1844866179/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (375344799/2000000000) := imul_nn (1844866179/10000000000) (375344799/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (232834191/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1483105631/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2433438637/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1555313811/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp107 rp108 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (20669409737178483727/512000000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400091/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5489/2048) (5093/524288) (by norm_num) hx18
  have hc18r : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8910554357/10000000000) := cos_encl2 _ (5489/2048) (isub (-4498737387/5000000000) (-8910554357/10000000000) (imul_py (-4477112903/5000000000) (-358152133/400000000) pt137.1 hd18.1 (by norm_num)) (imul_px (-5406121/1250000000) (5406121/1250000000) pt137.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4539155013/10000000000) := sin_encl2 _ (5489/2048) (iadd (4364979983/10000000000) (4539155013/10000000000) (imul_nn (2225981233/5000000000) (445217253/1000000000) pt137.2 hd18.1 (by norm_num)) (imul_nx (-86982483/10000000000) (86982483/10000000000) pt137.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4498737387/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8910554357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364979983/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4539155013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1711275467/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-67028579/400000000) := imul_px (-1711275467/10000000000) (-67028579/400000000) hp18 hc18 (by norm_num)
  have hi18 : (820875991/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (107915621/1250000000) := imul_nn (820875991/10000000000) (107915621/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (617066443/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1290496787/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (813578657/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (397395259/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp109 rp110 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (168448409559079032291/4096000000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796047/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1759/512) (5169/524288) (by norm_num) hx19
  have hc19r : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95420259/100000000) := cos_encl2 _ (1759/512) (isub (-959962231/1000000000) (-95420259/100000000) (imul_py (-4785528343/5000000000) (-2392647881/2500000000) pt138.1 hd19.1 (by norm_num)) (imul_nx (-3570703/1250000000) (3570703/1250000000) pt138.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401444101/5000000000) := sin_encl2 _ (1759/512) (iadd (-598350549/2000000000) (-1401444101/5000000000) (imul_py (-1448695441/5000000000) (-579450013/2000000000) pt138.2 hd19.1 (by norm_num)) (imul_nx (-94361863/10000000000) (94361863/10000000000) pt138.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-959962231/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-95420259/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-598350549/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1401444101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-442496867/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-434811361/2500000000) := imul_px (-442496867/2500000000) (-434811361/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-551622209/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-25544421/500000000) := imul_px (-551622209/10000000000) (-25544421/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-46116841/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-448748657/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2702692419/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (346306417/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp111 rp112 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (171382847637696380241/4096000000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1091119/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (1063/256) (2607/262144) (by norm_num) hx20
  have hc20r : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5227726077/10000000000) := cos_encl2 _ (1063/256) (isub (-5396501609/10000000000) (-5227726077/10000000000) (imul_py (-5312245191/10000000000) (-1062396499/2000000000) pt139.1 hd20.1 (by norm_num)) (imul_nx (-42128209/5000000000) (42128209/5000000000) pt139.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168381241/200000000) := sin_encl2 _ (1063/256) (iadd (-341005627/400000000) (-168381241/200000000) (imul_py (-2118077711/2500000000) (-8471891881/10000000000) pt139.2 hd20.1 (by norm_num)) (imul_nx (-52829831/10000000000) (52829831/10000000000) pt139.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396501609/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5227726077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-341005627/400000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-168381241/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-193226559/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-925027317/10000000000) := imul_px (-193226559/2000000000) (-925027317/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-381562843/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-744861367/5000000000) := imul_px (-381562843/2500000000) (-744861367/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-105952691/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-686887987/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1176441047/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (493335359/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp113 rp114 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (174174084139665415529/4096000000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5079423/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (2475/512) (10623/1048576) (by norm_num) hx21
  have hc21r : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1313520557/10000000000) := cos_encl2 _ (2475/512) (isub (556168357/5000000000) (1313520557/10000000000) (imul_nn (151612189/1250000000) (1212959759/10000000000) pt140.1 hd21.1 (by norm_num)) (imul_nx (-50280399/5000000000) (50280399/5000000000) pt140.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239170763/1250000000) := sin_encl2 _ (2475/512) (iadd (-2484613049/2500000000) (-1239170763/1250000000) (imul_py (-9926163843/10000000000) (-9925654457/10000000000) pt140.2 hd21.1 (by norm_num)) (imul_px (-12288353/10000000000) (12288353/10000000000) pt140.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (556168357/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1313520557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2484613049/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239170763/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (765399/40000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (114331031/5000000000) := imul_nn (765399/40000000) (114331031/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1730119073/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-34106941/200000000) := imul_px (-1730119073/10000000000) (-34106941/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-192770407/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-143139239/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-276839013/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (133997193/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp115 rp116 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (176835447714121951957/4096000000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869743/524288) (2880529/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11231/2048) (5393/524288) (by norm_num) hx22
  have hc22r : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7045836337/10000000000) := cos_encl2 _ (11231/2048) (isub (1724497201/2500000000) (7045836337/10000000000) (imul_nn (6971728143/10000000000) (3486048499/5000000000) pt141.1 hd22.1 (by norm_num)) (imul_nx (-73739339/10000000000) (73739339/10000000000) pt141.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709657581/1000000000) := sin_encl2 _ (11231/2048) (iadd (-7240389663/10000000000) (-709657581/1000000000) (imul_py (-1792168091/2500000000) (-7168293109/10000000000) pt141.2 hd22.1 (by norm_num)) (imul_px (-71717299/10000000000) (71717299/10000000000) pt141.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1724497201/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7045836337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7240389663/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-709657581/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (231027639/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (298557959/2500000000) := imul_nn (231027639/2000000000) (298557959/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1227207591/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1188393603/10000000000) := imul_px (-1227207591/10000000000) (-1188393603/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-6180527/80000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (12279481/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1780885617/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-920399217/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp117 rp118 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (89689244299518368527/2048000000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (798813/131072) (801571/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (12503/2048) (1379/131072) (by norm_num) hx23
  have hc23r : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9860284683/10000000000) := cos_encl2 _ (12503/2048) (isub (4911220259/5000000000) (9860284683/10000000000) (imul_nn (9841090257/10000000000) (76887773/78125000) pt142.1 hd23.1 (by norm_num)) (imul_nx (-18649739/10000000000) (18649739/10000000000) pt142.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333797993/2000000000) := sin_encl2 _ (12503/2048) (iadd (-1876174479/10000000000) (-333797993/2000000000) (imul_py (-443157819/2500000000) (-110783323/625000000) pt142.2 hd23.1 (by norm_num)) (imul_px (-103543203/10000000000) (103543203/10000000000) pt142.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911220259/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9860284683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876174479/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-333797993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (320626981/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (407286607/2500000000) := imul_nn (320626981/2000000000) (407286607/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-309987293/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-272398297/10000000000) := imul_px (-309987293/10000000000) (-272398297/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (83056903/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (52445761/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-209087291/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-596398757/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2705061/16777216) := rpow_mid 24 (by norm_num) rp119 rp120 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (181813281580321580209/4096000000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (106263/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (213/512) (2793/262144) (by norm_num) hx24
  have hc24r : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9190120259/10000000000) := cos_encl2 _ (213/512) (isub (9103487743/10000000000) (9190120259/10000000000) (imul_nn (9146544413/10000000000) (9147063589/10000000000) pt143.1 hd24.1 (by norm_num)) (imul_px (-4305667/1000000000) (4305667/1000000000) pt143.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (41386483/100000000) := sin_encl2 _ (213/512) (iadd (246469067/625000000) (41386483/100000000) (imul_nn (4040961999/10000000000) (4041191373/10000000000) pt143.2 hd24.1 (by norm_num)) (imul_px (-97456927/10000000000) (97456927/10000000000) pt143.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9103487743/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9190120259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (246469067/625000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (41386483/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1449682321/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (185220211/1250000000) := imul_nn (1449682321/10000000000) (185220211/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (125596469/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (651652/9765625) := imul_nn (125596469/2000000000) (651652/9765625) hp24 hs24 (by norm_num)
  have hS24 : (2280251351/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (79000651/250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-292578113/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-262752933/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1321195/8388608) := rpow_mid 25 (by norm_num) rp155 rp156 h1 h2
  have hx25r : (23018583383103856063/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (23018583383103856063/512000000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1022943/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (505/512) (11297/1048576) (by norm_num) hx25
  have hc25r : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2803706149/5000000000) := cos_encl2 _ (505/512) (isub (2713693119/5000000000) (2803706149/5000000000) (imul_nn (5517239159/10000000000) (5517559377/10000000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-89852921/10000000000) (89852921/10000000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8399500569/10000000000) := sin_encl2 _ (505/512) (iadd (8280127941/10000000000) (8399500569/10000000000) (imul_nn (8339572243/10000000000) (8340056267/10000000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-29722151/5000000000) (29722151/5000000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2713693119/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2803706149/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8280127941/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8399500569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (422061919/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (176632049/2000000000) := imul_nn (422061919/5000000000) (176632049/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1287812047/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (661455283/5000000000) := imul_nn (1287812047/10000000000) (661455283/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3124375189/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (808637257/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-87539259/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (7974047/100000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (637717/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2583545/16777216) := rpow_mid 26 (by norm_num) rp157 rp158 h1 h2
  have hx26r : (186392444843616901233/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (46620103362562249729/1024000000000000000) := imul_nn (186392444843616901233/4096000000000000000) (46620103362562249729/1024000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1597193/1048576) (1620215/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1571/1024) (11511/1048576) (by norm_num) hx26
  have hc26r : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (11894711/250000000) := cos_encl2 _ (1571/1024) (isub (32044831/1250000000) (11894711/250000000) (imul_nn (183031257/5000000000) (183042287/5000000000) pt145.1 hd26.1 (by norm_num)) (imul_px (-54851933/5000000000) (54851933/5000000000) pt145.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998657821/5000000000) := sin_encl2 _ (1571/1024) (iadd (4994337961/5000000000) (4998657821/5000000000) (imul_nn (4996347353/5000000000) (4996648429/5000000000) pt145.2 hd26.1 (by norm_num)) (imul_px (-125587/312500000) (125587/312500000) pt145.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (32044831/1250000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (11894711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4994337961/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998657821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (19488843/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (9158409/1250000000) := imul_nn (19488843/5000000000) (9158409/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (189839257/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1539499453/10000000000) := imul_nn (189839257/1250000000) (1539499453/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (25306823/80000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4116453557/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (671817769/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2336904153/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-876354371/5000000000) (-667269747/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (18766612669/10000000000) (32655040553/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (253354959/2500000000) (119059317/625000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (18027323763/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (33225450131/10000000000) := iadd (18027323763/10000000000) (33225450131/10000000000) (iadd (17013903927/10000000000) (31320501059/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5522834919/1250000000) (898778289/156250000) hT hS26 (by norm_num)
  have f2 := imul_py (-248752493/2500000000) (-283423121/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (2467910341/625000000) (20013492889/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (590317477/1250000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (4757563753/2500000000) := isub (590317477/1250000000) (4757563753/2500000000) (isub (22374762797/5000000000) (14629205117/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-31195831/10000000000) (-16443711/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (21211941511/10000000000) (2689050009/1250000000) hT hi26 (by norm_num)
  have hY := iadd (264759321/125000000) (21495956361/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (544402939/10000000000) (1023809957/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-327745001/5000000000) (-160176873/2500000000) hM hi26 (by norm_num)
  have hYI := isub (1185110431/10000000000) (1679299959/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977542843819/5000000000) (-61037651021/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (20732326507/10000000000) (2183380127/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7162189743/5000000000) (-3806570233/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3148647567/10000000000) (13130127/39062500) hwi hi26 (by norm_num)
  have hZ := iadd (-11175731919/10000000000) (-2125913977/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (80809811/10000000000) (79985153/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-300985334669/10000000000) (-148317981681/5000000000) hw hi26 (by norm_num)
  have hZI := isub (296716773173/10000000000) (12045812199/400000000) g3 g4 (by norm_num)
  have hPR2 : (905440741/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (11310724819/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2416952567/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (4850727277/2500000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (905440741/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2416952567/5000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (147/256) (37/64) (14309/1024) (2583545/16777216) (905440741/1250000000) (2416952567/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp160 rp161 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt159.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt159.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt159.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt159.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1300400209/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3238312413/5000000000) := imul_px (-1300400209/2000000000) (-3238312413/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-820561667/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1605605779/10000000000) := imul_px (-820561667/5000000000) (-1605605779/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (699599791/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1761687587/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-820561667/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1605605779/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp163 rp164 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt162.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt162.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt162.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt162.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4924456169/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2444301487/5000000000) := imul_px (-4924456169/10000000000) (-2444301487/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (973775359/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1992780233/10000000000) := imul_nn (973775359/5000000000) (1992780233/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-713228607/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-6826139/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (38303423/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (193587227/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp166 rp167 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3926871641/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3968424711/10000000000) := imul_nn (3926871641/10000000000) (3968424711/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (52056977/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (532857167/2500000000) := imul_nn (52056977/250000000) (532857167/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2500414427/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2603196911/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (74647077/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1259301561/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp169 rp170 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-442579659/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-349980081/1000000000) := imul_px (-442579659/1250000000) (-349980081/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-354939767/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1726155577/10000000000) := imul_px (-354939767/2000000000) (-1726155577/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-208044569/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-896603899/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (614007629/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (158489509/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp172 rp173 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt171.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt171.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt171.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt171.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (697733241/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3518960901/10000000000) := imul_nn (697733241/2000000000) (3518960901/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-252243547/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-459616577/10000000000) := imul_px (-252243547/5000000000) (-459616577/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (15302771/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1311178501/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21904107/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41603871/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp175 rp176 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt174.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt174.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt174.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt174.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-7052461/50000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-680836537/5000000000) := imul_px (-7052461/50000000) (-680836537/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1451028683/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2942478357/10000000000) := imul_nn (1451028683/5000000000) (2942478357/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (25948779/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (157585491/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3011577901/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (131012373/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp178 rp179 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-560979429/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-549400709/2500000000) := imul_px (-560979429/2500000000) (-549400709/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-507692327/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1983190377/10000000000) := imul_px (-507692327/2500000000) (-1983190377/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-301491639/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-234229727/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (980808593/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (323029737/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt180.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt180.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1997078649/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2043419579/10000000000) := imul_nn (1997078649/10000000000) (2043419579/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-488953623/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-190891401/1000000000) := imul_px (-488953623/2500000000) (-190891401/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (791112093/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1106500671/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-975005899/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-308397531/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp184 rp185 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt183.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt183.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt183.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt183.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (989057367/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1011242823/5000000000) := imul_nn (989057367/5000000000) (1011242823/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (336844867/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1730467361/10000000000) := imul_nn (336844867/2000000000) (1730467361/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2769226827/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3128986317/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (177304609/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1113672299/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt186.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt186.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt186.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt186.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-142456723/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-136707609/1250000000) := imul_px (-142456723/1250000000) (-136707609/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1102214949/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2243156267/10000000000) := imul_nn (1102214949/5000000000) (2243156267/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1629573043/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (407065089/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1456824167/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1678414283/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt189.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt189.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt189.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt189.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-295694143/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-584600577/2500000000) := imul_px (-295694143/1250000000) (-584600577/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-138391441/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-58838569/2500000000) := imul_px (-138391441/5000000000) (-58838569/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-735980101/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-303076863/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (659216363/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (312147429/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-157500343/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-743258819/10000000000) := imul_px (-157500343/2000000000) (-743258819/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2142206919/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-210767361/1000000000) := imul_px (-2142206919/10000000000) (-210767361/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-190435227/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-523167841/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (494658533/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (25345017/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp196 rp197 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt195.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt195.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt195.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt195.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1352194639/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1395557711/10000000000) := imul_nn (1352194639/10000000000) (1395557711/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1692015747/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-825381213/5000000000) := imul_px (-1692015747/10000000000) (-825381213/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-171287177/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (349222029/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-598678607/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-318480873/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp199 rp200 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt198.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt198.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt198.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt198.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2059535441/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2084534381/10000000000) := imul_nn (2059535441/10000000000) (2084534381/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (145724113/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (92498581/5000000000) := imul_nn (145724113/10000000000) (92498581/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (236031033/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (243375641/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1051633101/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-56495573/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp202 rp203 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt201.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt201.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt201.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt201.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1093999453/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1136804101/10000000000) := imul_nn (1093999453/10000000000) (1136804101/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (821775097/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1682208123/10000000000) := imul_nn (821775097/5000000000) (1682208123/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2982247717/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3570560511/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (591917093/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1230243539/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp205 rp206 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt204.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt204.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt204.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt204.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-507906693/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-467067701/10000000000) := imul_px (-507906693/10000000000) (-467067701/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (463900459/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (942809853/5000000000) := imul_nn (463900459/2500000000) (942809853/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (77323157/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (310349281/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2447518929/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (623172649/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp208 rp209 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt207.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt207.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt207.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt207.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-410600697/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1606034521/10000000000) := imul_px (-410600697/2500000000) (-1606034521/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (905907567/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (473938029/5000000000) := imul_nn (905907567/10000000000) (473938029/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (207984559/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1497458289/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (52397289/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4063739303/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp211 rp212 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt210.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt210.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt210.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt210.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-444102957/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-873905887/5000000000) := imul_px (-444102957/2500000000) (-873905887/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-221584757/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-40396243/1000000000) := imul_px (-221584757/5000000000) (-40396243/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-118059199/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-50070697/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1455128491/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3659776873/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt213.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt213.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt213.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt213.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-208285139/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-500237031/5000000000) := imul_px (-208285139/2000000000) (-500237031/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1451403433/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1413932627/10000000000) := imul_px (-1451403433/10000000000) (-1413932627/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1985899287/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1250827547/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1458853549/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1122922123/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp217 rp218 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt216.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt216.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt216.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt216.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (43547929/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (24688117/2000000000) := imul_nn (43547929/5000000000) (24688117/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-859042277/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-339106277/2000000000) := imul_px (-859042277/5000000000) (-339106277/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1898803429/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-563693481/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-51846201/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (550312861/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (471212519/10000000000) (801057697/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-904318121/2500000000) (4799367/6250000) hT hI21 (by norm_num)
  have e3 := icmul (914506509/5000000000) (518450457/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1317046947/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5536148591/5000000000) := iadd (-1317046947/10000000000) (5536148591/5000000000) (iadd (-629211993/2000000000) (8480044897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26495632321/10000000000) (-15723965421/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-232163239/10000000000) (109363081/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-18039887817/5000000000) (-7121231817/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (9001163683/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (5146993363/2500000000) := isub (9001163683/10000000000) (5146993363/2500000000) (isub (-13302497701/5000000000) (-7745901091/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-52076497/10000000000) (-18201673/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-11986953453/5000000000) (-11824013301/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-24025983403/10000000000) (-5921107487/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (607374533/5000000000) (430618081/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (708679133/10000000000) (362408461/5000000000) hM hi21 (by norm_num)
  have hYI := isub (30620759/625000000) (1013793191/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949556813837/10000000000) (-973839282989/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21792602539/10000000000) (22893047333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-150409021/62500000) (-16963473581/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1966609551/5000000000) (-923751039/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (-13999331231/5000000000) (-20658477737/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (189804541/10000000000) (70648279/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (6604700273/200000000) (3349503449/100000000) hw hi21 (by norm_num)
  have hZI := isub (-334760540359/10000000000) (-164976210267/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10414062223/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (11501655399/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1791463061/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9516836189/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10414062223/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1791463061/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (37/64) (149/256) (57155/4096) (1443053/8388608) (10414062223/10000000000) (1791463061/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp219 rp220 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt159.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt159.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt159.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt159.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-202638121/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-807389093/1250000000) := imul_px (-202638121/312500000) (-807389093/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-409171449/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1601264397/10000000000) := imul_px (-409171449/2500000000) (-1601264397/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (109861879/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (442610907/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-409171449/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1601264397/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp221 rp222 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt162.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt162.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt162.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt162.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1225842197/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4867668553/10000000000) := imul_px (-1225842197/2500000000) (-4867668553/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1939210739/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4960617/25000000) := imul_nn (1939210739/10000000000) (4960617/25000000) hp3 hs3 (by norm_num)
  have hS3 : (-69389433/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1326781297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (302524943/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (382982403/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp223 rp224 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (244104003/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (394699301/1000000000) := imul_nn (244104003/625000000) (394699301/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (414206691/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (264989721/1250000000) := imul_nn (414206691/2000000000) (264989721/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (629468847/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2620211713/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1186779199/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2502900171/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp225 rp226 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3518447339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1738933427/5000000000) := imul_px (-3518447339/10000000000) (-1738933427/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1763576417/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-428834353/2500000000) := imul_px (-1763576417/10000000000) (-428834353/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1000571951/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-857655141/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (609981981/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (787562759/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp227 rp228 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt171.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt171.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt171.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt171.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (692866847/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1747208729/5000000000) := imul_nn (692866847/2000000000) (1747208729/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-125242121/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-228205473/5000000000) := imul_px (-125242121/2500000000) (-228205473/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (615940571/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2636762317/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (109013497/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (331151813/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp229 rp230 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt174.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt174.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt174.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt174.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1399811377/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-337840459/2500000000) := imul_px (-1399811377/10000000000) (-337840459/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (720020401/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2920196709/10000000000) := imul_nn (720020401/2500000000) (2920196709/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1063950907/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1285400481/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2989095101/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1625674261/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp231 rp232 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1112882323/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2179824433/10000000000) := imul_px (-1112882323/5000000000) (-2179824433/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2014340587/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1967146551/10000000000) := imul_px (-2014340587/10000000000) (-1967146551/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1161813739/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-55901497/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (487377257/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1284201971/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp233 rp234 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt180.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt180.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (99000563/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1012978091/5000000000) := imul_nn (99000563/500000000) (1012978091/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-969549891/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-473150023/2500000000) := imul_px (-969549891/5000000000) (-473150023/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (818197521/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (113153223/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-241086317/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-608398121/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp235 rp236 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt183.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt183.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt183.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt183.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (980201197/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (125273511/625000000) := imul_nn (980201197/5000000000) (125273511/625000000) hp10 hc10 (by norm_num)
  have hi10 : (834571767/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (857486321/5000000000) := imul_nn (834571767/5000000000) (857486321/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (555719983/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1567954203/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (352399133/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1106574521/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp237 rp238 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt186.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt186.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt186.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt186.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1129028779/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1083464761/10000000000) := imul_px (-1129028779/10000000000) (-1083464761/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1091939089/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (69445103/312500000) := imul_nn (1091939089/5000000000) (69445103/312500000) hp11 hs11 (by norm_num)
  have hS11 : (25774549/156250000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (410488729/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (722169111/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3328817817/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp239 rp240 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt189.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt189.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt189.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt189.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2342702317/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2315814209/10000000000) := imul_px (-2342702317/10000000000) (-2315814209/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-34263651/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-233080841/10000000000) := imul_px (-34263651/1250000000) (-233080841/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-693131181/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-65842641/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (653641809/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (193483561/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp241 rp242 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-779650927/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-367924497/5000000000) := imul_px (-779650927/10000000000) (-367924497/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-53021269/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-130416339/625000000) := imul_px (-53021269/250000000) (-130416339/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-368195527/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-499609779/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (123429119/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (31533611/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp243 rp244 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt195.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt195.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt195.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt195.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1338326623/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1381244897/10000000000) := imul_nn (1338326623/10000000000) (1381244897/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-334932493/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1633832319/10000000000) := imul_px (-334932493/2000000000) (-1633832319/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-26891097/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (382025339/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1180945989/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-624756767/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp245 rp246 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt198.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt198.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt198.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt198.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (254732997/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (515649853/2500000000) := imul_nn (254732997/1250000000) (515649853/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (144190731/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (183050489/10000000000) := imul_nn (144190731/10000000000) (183050489/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1903408491/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2444624751/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-518377629/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-220853139/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp247 rp248 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt201.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt201.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt201.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt201.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (541107427/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1124558397/10000000000) := imul_nn (541107427/5000000000) (1124558397/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (203230727/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1664087301/10000000000) := imul_nn (203230727/1250000000) (1664087301/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (597124669/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (892295787/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (294545279/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1222381023/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp249 rp250 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt204.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt204.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt204.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt204.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-31394791/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-230963491/5000000000) := imul_px (-31394791/625000000) (-230963491/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1835178401/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (466216629/2500000000) := imul_nn (1835178401/10000000000) (466216629/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2483306689/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1553628083/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2424268959/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3087247539/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp251 rp252 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt207.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt207.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt207.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt207.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-202995411/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1588003459/10000000000) := imul_px (-202995411/1250000000) (-1588003459/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (895736879/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (937234113/10000000000) := imul_nn (895736879/10000000000) (937234113/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (859343401/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1519252707/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1660002919/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1006120413/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp253 rp254 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt210.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt210.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt210.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt210.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1756097109/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-863911777/5000000000) := imul_px (-1756097109/10000000000) (-863911777/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-438101509/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-399342659/10000000000) := imul_px (-438101509/10000000000) (-399342659/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-224188427/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-208570847/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2881904329/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3625138993/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp255 rp256 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt213.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt213.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt213.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt213.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-257327397/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-39553391/400000000) := imul_px (-257327397/2500000000) (-39553391/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-717258791/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1397483257/10000000000) := imul_px (-717258791/5000000000) (-1397483257/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-30094739/156250000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-598702811/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1447386747/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (278456967/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (99160153/2000000000) (805034269/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (10093543711/5000000000) (15542195263/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-257327397/125000000) (-39553391/20000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (96696427/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (2422545859/2000000000) := iadd (96696427/10000000000) (2422545859/2000000000) (iadd (20682888187/10000000000) (6377884959/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13438006309/5000000000) (-1670053427/1000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-232772621/2500000000) (-299654287/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-717258791/250000000) (-1397483257/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (209120137/1250000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (6460453927/5000000000) := isub (209120137/1250000000) (6460453927/5000000000) (isub (-6569176011/2500000000) (-7884721893/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (409439399/10000000000) (215109621/5000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-20017053809/10000000000) (-19491070191/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-1960761441/1000000000) (-19060850949/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7181419617/5000000000) (-6895770633/5000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (578645411/10000000000) (599583521/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-2992484551/2000000000) (-14370186677/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-974775202573/5000000000) (-1947672157287/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11441116333/5000000000) (5995798111/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (96296297971/5000000000) (200669092431/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-860107781/2500000000) (-3197753703/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (94576082409/5000000000) (24683917341/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1234306497/5000000000) (-1131337369/5000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (272183922993/10000000000) (139833216659/5000000000) hw hi20 (by norm_num)
  have hZI := isub (-35266880789/1250000000) (-274446597731/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10415255921/10000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (4547866749/2000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7682491741/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (9629295871/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10415255921/10000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7682491741/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (149/256) (75/128) (57155/4096) (2934135/16777216) (10415255921/10000000000) (7682491741/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp160 rp161 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt257.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt257.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt257.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt257.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1298956559/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-202170339/312500000) := imul_px (-1298956559/2000000000) (-202170339/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-6520823/39062500) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-204300139/1250000000) := imul_px (-6520823/39062500) (-204300139/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (701043441/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (110329661/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6520823/39062500) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-204300139/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp163 rp164 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt258.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt258.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt258.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt258.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-617311341/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4903164453/10000000000) := imul_px (-617311341/1250000000) (-4903164453/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (382397807/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (978181599/5000000000) := imul_nn (382397807/2000000000) (978181599/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1433273523/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1372615301/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (242658347/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (160981043/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp166 rp167 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt259.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt259.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt259.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt259.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1954108887/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (789948357/2000000000) := imul_nn (1954108887/5000000000) (789948357/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2117124187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (433162109/2000000000) := imul_nn (2117124187/10000000000) (433162109/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2474944251/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (644281621/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1179891267/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2487772631/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp169 rp170 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt260.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt260.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt260.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt260.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3522011211/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1740208039/5000000000) := imul_px (-3522011211/10000000000) (-1740208039/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-453223621/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-70535463/400000000) := imul_px (-453223621/2500000000) (-70535463/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-13088337/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-451644797/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (10937761/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (90548257/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp172 rp173 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt261.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt261.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt261.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt261.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3494255013/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3524183723/10000000000) := imul_nn (3494255013/10000000000) (3524183723/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-115901273/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-209158053/5000000000) := imul_px (-115901273/2500000000) (-209158053/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2447188053/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2620894129/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (41641479/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6121399/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp175 rp176 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt262.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt262.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt262.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt262.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-724609139/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-34993883/250000000) := imul_px (-724609139/5000000000) (-34993883/250000000) hp7 hc7 (by norm_num)
  have hi7 : (144160241/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2924279949/10000000000) := imul_nn (144160241/500000000) (2924279949/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (39918791/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1221138809/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1483243889/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3230349899/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp178 rp179 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt263.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt263.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt263.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt263.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2216445251/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2169787067/10000000000) := imul_px (-2216445251/10000000000) (-2169787067/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2060947453/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1006678053/5000000000) := imul_px (-2060947453/10000000000) (-1006678053/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-304618869/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-474324129/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (36221613/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1216993793/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp181 rp182 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt264.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt264.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt264.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt264.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2024644413/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1035084097/5000000000) := imul_nn (2024644413/10000000000) (1035084097/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-240845309/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1880369349/10000000000) := imul_px (-240845309/1250000000) (-1880369349/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (806168937/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (17523749/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1021222147/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-165843889/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp184 rp185 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt265.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt265.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt265.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt265.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1952004061/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1996456941/10000000000) := imul_nn (1952004061/10000000000) (1996456941/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (171445201/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (880199193/5000000000) := imul_nn (171445201/1000000000) (880199193/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1379086499/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3117976877/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (693229863/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (109702283/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1174363093/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-564083731/5000000000) := imul_px (-1174363093/10000000000) (-564083731/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (437295773/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2225675221/10000000000) := imul_nn (437295773/2000000000) (2225675221/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (316761981/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (397961883/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (359963591/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3322698051/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt267.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt267.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt267.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt267.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-9224403/39062500) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2333650163/10000000000) := imul_px (-9224403/39062500) (-2333650163/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-78759121/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-272828501/10000000000) := imul_px (-78759121/2500000000) (-272828501/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-777637263/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-85960187/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (641168061/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (60997391/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt268.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt268.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt268.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt268.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-376052877/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-707895001/10000000000) := imul_px (-376052877/5000000000) (-707895001/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2154394031/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2120306339/10000000000) := imul_px (-2154394031/10000000000) (-2120306339/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1529743017/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1051735749/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (410278213/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (929563211/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp196 rp197 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt269.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt269.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt269.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt269.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (276234667/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (71245381/500000000) := imul_nn (276234667/2000000000) (71245381/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1667950427/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1626018759/10000000000) := imul_px (-1667950427/10000000000) (-1626018759/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-74284841/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (373171871/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-628836107/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-174113887/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp199 rp200 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt270.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt270.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt270.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt270.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2055898461/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (520382017/2500000000) := imul_nn (2055898461/10000000000) (520382017/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (183015481/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (22251509/1000000000) := imul_nn (183015481/10000000000) (22251509/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1907328779/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2454699939/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1074656733/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-236970229/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp202 rp203 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt271.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt271.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt271.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt271.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1062735269/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (276496137/2500000000) := imul_nn (1062735269/10000000000) (276496137/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (332799911/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (851284577/5000000000) := imul_nn (332799911/2000000000) (851284577/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (185629003/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3560684487/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (294671411/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (153578587/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp205 rp206 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt272.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt272.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt272.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt272.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-543768373/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-12556721/250000000) := imul_px (-543768373/10000000000) (-12556721/250000000) hp17 hc17 (by norm_num)
  have hi17 : (57676131/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (93817389/500000000) := imul_nn (57676131/312500000) (93817389/500000000) hp17 hs17 (by norm_num)
  have hS17 : (97051827/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3058415647/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1217489507/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (776244119/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp208 rp209 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt273.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt273.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt273.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt273.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-829780653/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-202947451/1250000000) := imul_px (-829780653/5000000000) (-202947451/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (43740219/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (183358189/2000000000) := imul_nn (43740219/500000000) (183358189/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (766734369/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1434836039/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1654891697/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4021767421/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp211 rp212 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt274.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt274.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt274.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt274.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1768124447/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1738889369/10000000000) := imul_px (-1768124447/10000000000) (-1738889369/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-477740801/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-27378559/625000000) := imul_px (-477740801/10000000000) (-27378559/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-500695039/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-30405333/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2832042593/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3583710477/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt275.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt275.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt275.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt275.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-63310723/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-486290941/5000000000) := imul_px (-63310723/625000000) (-486290941/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1470681719/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1433980147/10000000000) := imul_px (-1470681719/10000000000) (-1433980147/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1007180823/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-319158803/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (680680437/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (214973033/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp217 rp218 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt276.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt276.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt276.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt276.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (3785793/312500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (157681873/10000000000) := imul_nn (3785793/312500000) (157681873/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-857984493/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-846378739/5000000000) := imul_px (-857984493/5000000000) (-846378739/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-189321627/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1118953339/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-22163007/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (114243213/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (58460941/1250000000) (399350307/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-4950488541/10000000000) (1275909259/2000000000) hT hI21 (by norm_num)
  have e3 := icmul (79501653/312500000) (3311319333/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1938748117/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5244783121/5000000000) := iadd (-1938748117/10000000000) (5244783121/5000000000) (iadd (-4482801013/10000000000) (7178246909/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13215074799/5000000000) (-7806857677/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-96392711/5000000000) (74800149/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-18017674353/5000000000) (-17773953519/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (4484078571/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (10307209387/5000000000) := isub (4484078571/5000000000) (10307209387/5000000000) (isub (-3322468737/1250000000) (-3855232483/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-66522041/10000000000) (-50634981/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-23955697891/10000000000) (-23620496497/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-6005554983/2500000000) (-11835565739/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (211305663/1250000000) (2201309781/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (707519727/10000000000) (11311319/156250000) hM hi21 (by norm_num)
  have hYI := isub (120815111/1250000000) (746895027/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951396868229/10000000000) (-389903550267/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21802902221/10000000000) (11451931/5000000) hT h2s (by norm_num)
  have g1 := imul_py (-6153998263/2000000000) (-236175061/100000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1965115843/5000000000) (-3690702577/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-34700223001/10000000000) (-27308208677/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (132066039/5000000000) (180576193/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (165003037603/5000000000) (167426825263/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-20911844903/625000000) (-16482246141/500000000) g3 g4 (by norm_num)
  have hPR2 : (2439779581/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (22392310301/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (689352593/1000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (18823043557/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2439779581/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (689352593/1000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (37/64) (149/256) (28591/2048) (1443053/8388608) (2439779581/2500000000) (689352593/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp219 rp220 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt257.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt257.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt257.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt257.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-323861057/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1612989541/2500000000) := imul_px (-323861057/500000000) (-1612989541/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1664816879/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1629981871/10000000000) := imul_px (-1664816879/10000000000) (-1629981871/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (176138943/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (887010459/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1664816879/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1629981871/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp221 rp222 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt258.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt258.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt258.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt258.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-307333953/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-195286707/400000000) := imul_px (-307333953/625000000) (-195286707/400000000) hp3 hc3 (by norm_num)
  have hi3 : (1903801341/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1947985709/10000000000) := imul_nn (1903801341/10000000000) (1947985709/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-348641097/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1334125839/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (119492231/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (159001919/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp223 rp224 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt259.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt259.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt259.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt259.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (971777731/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3928410983/10000000000) := imul_nn (971777731/2500000000) (3928410983/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (263211297/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2154113963/10000000000) := imul_nn (263211297/1250000000) (2154113963/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (311568317/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (324285643/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1172337419/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2472117801/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp225 rp226 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt260.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt260.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt260.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt260.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3499938011/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3458603609/10000000000) := imul_px (-3499938011/10000000000) (-3458603609/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-360306537/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-438083769/2500000000) := imul_px (-360306537/2000000000) (-438083769/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-40295659/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-172863693/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (543142153/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (28791309/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp227 rp228 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt261.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt261.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt261.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt261.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3469884063/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3499603853/10000000000) := imul_nn (3469884063/10000000000) (3499603853/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-460371619/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3245301/78125000) := imul_px (-460371619/10000000000) (-3245301/78125000) hp6 hs6 (by norm_num)
  have hS6 : (615623147/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (658821347/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (41385267/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (304384197/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp229 rp230 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt262.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt262.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt262.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt262.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-287648841/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-277831141/2000000000) := imul_px (-287648841/2000000000) (-277831141/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2861371819/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1451068053/5000000000) := imul_nn (2861371819/10000000000) (1451068053/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1024248383/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1246129683/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2944142353/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3206520303/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp231 rp232 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt263.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt263.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt263.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt263.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-219851443/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2152233691/10000000000) := imul_px (-219851443/1000000000) (-2152233691/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1022137297/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-998534121/5000000000) := imul_px (-1022137297/5000000000) (-998534121/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1174266047/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-113263001/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (899867759/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1209452061/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp233 rp234 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt264.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt264.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt264.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt264.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1003670721/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2052476199/10000000000) := imul_nn (1003670721/5000000000) (2052476199/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-955148023/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-932149689/5000000000) := imul_px (-955148023/5000000000) (-932149689/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (166615079/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1146372191/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1010428287/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-654847317/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp235 rp236 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt265.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt265.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt265.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt265.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (24181569/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1978580533/10000000000) := imul_nn (24181569/125000000) (1978580533/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (339820109/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (872317831/5000000000) := imul_nn (339820109/2000000000) (872317831/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (553520183/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (781238181/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (344336129/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (217957669/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp237 rp238 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt266.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt266.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt266.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt266.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1163414493/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1117649649/10000000000) := imul_px (-1163414493/10000000000) (-1117649649/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1083047251/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1102462613/5000000000) := imul_nn (1083047251/5000000000) (1102462613/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (802093211/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (80292123/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (71369169/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3294713571/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp239 rp240 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt267.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt267.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt267.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt267.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-584659001/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2311107967/10000000000) := imul_px (-584659001/2500000000) (-2311107967/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-311993287/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-270193079/10000000000) := imul_px (-311993287/10000000000) (-270193079/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-367224791/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-75951223/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2542773473/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (756130123/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp241 rp242 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt268.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt268.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt268.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt268.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-744607837/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-700837731/10000000000) := imul_px (-744607837/10000000000) (-700837731/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-266614547/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2099168213/10000000000) := imul_px (-266614547/1250000000) (-2099168213/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1479057419/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1004642623/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (409857097/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (925352279/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp243 rp244 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt269.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt269.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt269.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt269.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (341752029/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (705146897/5000000000) := imul_nn (341752029/2500000000) (705146897/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-825421979/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-804671211/5000000000) := imul_px (-825421979/5000000000) (-804671211/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-112049303/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (405651171/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1240986861/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-683990143/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp245 rp246 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt270.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt270.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt270.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt270.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2034265267/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2059624733/10000000000) := imul_nn (2034265267/10000000000) (2059624733/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (181089701/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (110086813/5000000000) := imul_nn (181089701/10000000000) (110086813/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (480553991/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2407496/9765625) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-26497429/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-463816517/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp247 rp248 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt271.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt271.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt271.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt271.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1051287449/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (68379427/625000000) := imul_nn (1051287449/10000000000) (68379427/625000000) hp16 hc16 (by norm_num)
  have hi16 : (102879681/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1684229003/10000000000) := imul_nn (102879681/625000000) (1684229003/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2973503413/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (222459171/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (73272217/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (610206243/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp249 rp250 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt272.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt272.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt272.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt272.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-537783641/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-124185171/2500000000) := imul_px (-537783641/10000000000) (-124185171/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (912661221/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1855696637/10000000000) := imul_nn (912661221/5000000000) (1855696637/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (608929943/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (765651513/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1205750089/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3076109123/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp251 rp252 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt273.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt273.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt273.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt273.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-328185833/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1605351567/10000000000) := imul_px (-328185833/2000000000) (-1605351567/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (86498289/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (906497997/10000000000) := imul_nn (86498289/1000000000) (906497997/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (794790607/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (291450897/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (819120767/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (49782589/125000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp253 rp254 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt274.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt274.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt274.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt274.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1747904501/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1719003187/10000000000) := imul_px (-1747904501/10000000000) (-1719003187/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-94455489/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-433047263/10000000000) := imul_px (-94455489/2000000000) (-433047263/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-476556947/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-130874351/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2804205623/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3549559857/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp255 rp256 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt275.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt275.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt275.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt275.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1001186501/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-192253417/2000000000) := imul_px (-1001186501/10000000000) (-192253417/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1453571581/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1417297549/10000000000) := imul_px (-1453571581/10000000000) (-1417297549/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-390860079/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1223015787/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (675317021/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (533065577/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp277 rp278 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt276.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt276.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt276.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt276.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (59856579/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (155817733/10000000000) := imul_nn (59856579/5000000000) (155817733/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-169568253/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1672745177/10000000000) := imul_px (-169568253/1000000000) (-1672745177/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1834587237/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-533599027/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-43131061/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (459517131/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (220943347/5000000000) (153360027/2000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-963406379/2000000000) (6415065573/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (1256988159/5000000000) (3272172393/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1861168883/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (10454038101/10000000000) := iadd (-1861168883/10000000000) (10454038101/10000000000) (iadd (-4375145201/10000000000) (1795466427/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-640291549/250000000) (-7445764743/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-192063801/10000000000) (72109743/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-3560933313/1000000000) (-35127648717/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (9371767271/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (4181973489/2000000000) := isub (9371767271/10000000000) (4181973489/2000000000) (isub (-12877940723/5000000000) (-2939893137/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2035217/312500000) (-49568729/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-5918122463/2500000000) (-11670623851/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-5934404199/2500000000) (-23390816431/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (835230169/5000000000) (2175285549/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (692621049/10000000000) (177185577/2500000000) hM hi21 (by norm_num)
  have hYI := isub (96171803/1000000000) (2965329/20000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975695229769/5000000000) (-487377835661/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (5723261833/2500000000) (4798904419/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-30406123761/10000000000) (-11669107969/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2034354597/5000000000) (-3829423451/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-6894966591/2000000000) (-27167639389/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (274059899/10000000000) (93469301/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (326103569591/10000000000) (66178774229/2000000000) hw hi21 (by norm_num)
  have hZI := isub (-165309905623/5000000000) (-325729692387/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9697434439/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (22215038407/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7318451643/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9568215143/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9697434439/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7318451643/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (149/256) (75/128) (28591/2048) (1425993/8388608) (9697434439/10000000000) (7318451643/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp279 rp280 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt159.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt159.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt159.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt159.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6466886721/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6441647471/10000000000) := imul_px (-6466886721/10000000000) (-6441647471/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-81613019/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-79846731/500000000) := imul_px (-81613019/500000000) (-79846731/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3533113279/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3558352529/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-81613019/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-79846731/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp281 rp282 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt162.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt162.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt162.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt162.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4882371147/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-969364831/2000000000) := imul_px (-4882371147/10000000000) (-969364831/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1885651/9765625) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (987874841/5000000000) := imul_nn (1885651/9765625) (987874841/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-337314467/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-644235813/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (74661561/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (189407531/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp283 rp284 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3884571321/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3925676763/10000000000) := imul_nn (3884571321/10000000000) (3925676763/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2059848739/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2108468877/10000000000) := imul_nn (2059848739/10000000000) (2108468877/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2535313453/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2637205137/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2358494983/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2487283939/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp285 rp286 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3496396537/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3456070759/10000000000) := imul_px (-3496396537/10000000000) (-3456070759/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1752523737/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1704587243/10000000000) := imul_px (-1752523737/10000000000) (-1704587243/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-240270771/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-409432811/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (302985623/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (97837087/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp287 rp288 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt171.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt171.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt171.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt171.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3440172183/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (867511349/2500000000) := imul_nn (3440172183/10000000000) (867511349/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-124368611/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-453227701/10000000000) := imul_px (-124368611/2500000000) (-453227701/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2479089099/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1325589887/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (54248401/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (65893799/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp289 rp290 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt174.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt174.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt174.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt174.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-347302837/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1341128939/10000000000) := imul_px (-347302837/2500000000) (-1341128939/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (571654561/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2898083607/10000000000) := imul_nn (571654561/2000000000) (2898083607/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1089877751/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (262010167/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2966769607/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1613776301/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp291 rp292 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1103879217/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-135136857/625000000) := imul_px (-1103879217/5000000000) (-135136857/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-79921791/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1951232389/10000000000) := imul_px (-79921791/400000000) (-1951232389/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1117880683/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-852138877/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (30272651/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1276320213/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp293 rp294 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt180.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt180.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (392617939/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2008642019/10000000000) := imul_nn (392617939/2000000000) (2008642019/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1922527909/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-46910639/250000000) := imul_px (-1922527909/10000000000) (-46910639/250000000) hp9 hs9 (by norm_num)
  have hS9 : (211302253/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (578251571/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-953803077/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-600105347/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp295 rp296 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt183.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt183.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt183.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt183.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1942848581/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1986428707/10000000000) := imul_nn (1942848581/10000000000) (1986428707/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (413549427/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (849808267/5000000000) := imul_nn (413549427/2500000000) (849808267/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2788057593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3142931849/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (700394631/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1099511187/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp297 rp298 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt186.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt186.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt186.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt186.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1118502949/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-536681701/5000000000) := imul_px (-1118502949/10000000000) (-536681701/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (432703489/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2201525529/10000000000) := imul_nn (432703489/2000000000) (2201525529/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (417388661/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2069568447/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (715978019/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (825259179/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp299 rp300 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt189.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt189.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt189.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt189.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-232007271/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1146721981/5000000000) := imul_px (-232007271/1000000000) (-1146721981/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-135730709/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-57707333/2500000000) := imul_px (-135730709/5000000000) (-57707333/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-325259033/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-44775103/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1296225329/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (383775923/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp301 rp302 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-771878307/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-91064137/1250000000) := imul_px (-771878307/10000000000) (-91064137/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-419941447/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-16526871/80000000) := imul_px (-419941447/2000000000) (-16526871/80000000) hp13 hs13 (by norm_num)
  have hS13 : (-1422396373/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-952388611/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (492743423/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1004348509/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp303 rp304 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt195.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt195.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt195.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt195.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (52984051/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1367078963/10000000000) := imul_nn (52984051/400000000) (1367078963/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-331497453/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-808538191/5000000000) := imul_px (-331497453/2000000000) (-808538191/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-48897549/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (25918147/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-582371921/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-612727873/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp305 rp306 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt198.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt198.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt198.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt198.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (403284099/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1020447869/5000000000) := imul_nn (403284099/2000000000) (1020447869/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (142673479/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (90562171/5000000000) := imul_nn (142673479/10000000000) (90562171/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1918625397/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (245558609/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1022070363/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-431603531/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp307 rp308 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt201.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt201.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt201.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt201.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (535278651/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (556222317/5000000000) := imul_nn (535278651/5000000000) (556222317/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (321666461/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (411540431/2500000000) := imul_nn (321666461/2000000000) (411540431/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2989182699/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (892007681/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (293130971/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1214558193/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp309 rp310 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt204.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt204.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt204.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt204.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-496787983/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-456842887/10000000000) := imul_px (-496787983/10000000000) (-456842887/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (453744981/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (922170571/5000000000) := imul_nn (453744981/2500000000) (922170571/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (623098679/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3111187837/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1200620933/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (611779867/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp311 rp312 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt207.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt207.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt207.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt207.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-200716371/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1570175231/10000000000) := imul_px (-200716371/1250000000) (-1570175231/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (885680603/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (926711737/10000000000) := imul_nn (885680603/10000000000) (926711737/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (221665937/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (770506303/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3286922469/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (62275173/156250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp313 rp314 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt210.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt210.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt210.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt210.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-173601417/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-53377027/312500000) := imul_px (-173601417/1000000000) (-53377027/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-433091327/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-197387969/5000000000) := imul_px (-433091327/10000000000) (-197387969/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-424675211/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-83526129/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1426915571/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1795417567/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (68517527/10000000000) (1099013/31250000) hM hS19 (by norm_num)
  have e2 := imul_nn (19901570493/5000000000) (25053000743/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-3298426923/1000000000) (-1014163513/312500000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (6887389283/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (1800445323/1000000000) := iadd (6887389283/10000000000) (1800445323/1000000000) (iadd (39871658513/10000000000) (25228842823/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1185171469/1000000000) (-465984443/2000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1486830173/10000000000) (-1170516679/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-8228735213/10000000000) (-3750371411/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-3180455189/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7385643171/10000000000) := isub (-3180455189/10000000000) (7385643171/10000000000) (isub (-10681198011/10000000000) (-421546021/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (700573479/10000000000) (11231537/156250000) hM hr19 (by norm_num)
  have u2 := imul_px (-1510823657/2500000000) (-5506044869/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-5342721149/10000000000) (-4787226501/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24224094211/10000000000) (-11911417181/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (80959909/5000000000) (89663439/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-24403421089/10000000000) (-1199237709/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949543691279/10000000000) (-97383272171/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2996482849/1250000000) (5014667511/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (332673891073/10000000000) (33844354731/1000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-135738063/1250000000) (-946351461/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (331587986569/10000000000) (337497195849/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4352766929/10000000000) (-818909931/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (76889145233/10000000000) (84433046431/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-1109822667/125000000) (-10122961861/1250000000) g3 g4 (by norm_num)
  have hPR2 : (10735335807/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2769508083/1250000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4211255219/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (2404020259/1250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10735335807/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4211255219/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (75/128) (151/256) (57155/4096) (2988481/16777216) (10735335807/10000000000) (4211255219/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp315 rp316 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt159.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt159.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt159.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt159.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1289880087/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6424229583/10000000000) := imul_px (-1289880087/2000000000) (-6424229583/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-203480849/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-159261659/1000000000) := imul_px (-203480849/1250000000) (-159261659/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (710119913/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3575770417/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-203480849/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-159261659/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp317 rp318 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt162.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt162.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt162.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt162.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-24307319/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2413034337/5000000000) := imul_px (-24307319/50000000) (-2413034337/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (480659483/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (122955569/625000000) := imul_nn (480659483/2500000000) (122955569/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-262172847/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1250298257/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (14739557/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (187336257/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp319 rp320 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3863592409/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (390447597/1000000000) := imul_nn (3863592409/10000000000) (390447597/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (3277959/16000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2097081997/10000000000) := imul_nn (3277959/16000000) (2097081997/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1276364087/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2654177713/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (468703103/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2471754511/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp321 rp322 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt168.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt168.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt168.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt168.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3474484333/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3434410931/10000000000) := imul_px (-3474484333/10000000000) (-3434410931/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-870770263/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-846952141/5000000000) := imul_px (-870770263/5000000000) (-846952141/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-921756159/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-390116609/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (601974989/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (777850229/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp323 rp324 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt171.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt171.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt171.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt171.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (85404457/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (861460883/2500000000) := imul_nn (85404457/250000000) (861460883/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-123501201/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-450066609/10000000000) := imul_px (-123501201/2500000000) (-450066609/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2494422121/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1332805157/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21594037/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (16389181/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp325 rp326 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt174.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt174.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt174.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt174.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1378691853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-10647787/80000000) := imul_px (-1378691853/10000000000) (-10647787/80000000) hp7 hc7 (by norm_num)
  have hi7 : (1418314411/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2876138513/10000000000) := imul_nn (1418314411/5000000000) (2876138513/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (278932567/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1334636939/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2944599007/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3203922133/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp327 rp328 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt177.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt177.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt177.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt177.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1094948873/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-428939559/2000000000) := imul_px (-1094948873/5000000000) (-428939559/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1981880663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1935447097/10000000000) := imul_px (-1981880663/10000000000) (-1935447097/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-537083739/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-101257607/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (120339793/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (317118759/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp329 rp330 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt180.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt180.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1946312671/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1991475789/10000000000) := imul_nn (1946312671/10000000000) (1991475789/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-953048813/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-465097297/2500000000) := imul_px (-953048813/5000000000) (-465097297/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (872145193/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1181414933/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-471689641/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-73989269/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp331 rp332 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt183.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt183.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt183.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt183.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (962725973/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1968641871/10000000000) := imul_nn (962725973/5000000000) (1968641871/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1639385707/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (210549733/1250000000) := imul_nn (1639385707/10000000000) (210549733/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2797597139/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (787514201/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27840257/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8535029/78125000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp333 rp334 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt186.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt186.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt186.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt186.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-221614987/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-265839133/2500000000) := imul_px (-221614987/2000000000) (-265839133/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2143347167/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2181000291/10000000000) := imul_nn (2143347167/10000000000) (2181000291/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (422380551/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (130418767/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (354919199/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3273484003/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp335 rp336 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt189.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt189.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt189.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt189.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-574415339/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1135645193/5000000000) := imul_px (-574415339/2500000000) (-1135645193/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-53767833/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-228599631/10000000000) := imul_px (-53767833/2000000000) (-228599631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-38008697/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-92295057/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2570514427/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (761221093/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp337 rp338 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-11940363/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-22539073/312500000) := imul_px (-11940363/156250000) (-22539073/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-16240427/78125000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-511315931/2500000000) := imul_px (-16240427/78125000) (-511315931/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-85770149/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-18116809/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (491739771/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (124952581/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp339 rp340 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt195.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt195.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt195.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt195.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (52440639/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (676529381/5000000000) := imul_nn (52440639/400000000) (676529381/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-328097751/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-320098283/2000000000) := imul_px (-328097751/2000000000) (-320098283/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-61306409/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (55902289/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-143593623/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-600870767/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp341 rp342 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt198.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt198.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt198.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt198.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (997601311/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1009710193/5000000000) := imul_nn (997601311/5000000000) (1009710193/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (4411631/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (179218459/10000000000) := imul_nn (4411631/312500000) (179218459/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1933896213/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1233319349/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-125947099/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-105413077/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp343 rp344 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt201.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt201.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt201.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt201.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (26475629/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1100461467/10000000000) := imul_nn (26475629/250000000) (1100461467/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1591007201/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (814214699/5000000000) := imul_nn (1591007201/10000000000) (814214699/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2992921373/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (713420033/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (583430409/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (120677709/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp345 rp346 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt204.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt204.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt204.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt204.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-245660103/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-112953709/2500000000) := imul_px (-245660103/5000000000) (-112953709/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1795004103/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1824041849/10000000000) := imul_nn (1795004103/10000000000) (1824041849/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2501601167/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3115285329/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (148652157/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3030818939/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp347 rp348 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt207.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt207.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt207.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt207.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-317540749/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1552546747/10000000000) := imul_px (-317540749/2000000000) (-1552546747/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (175147399/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (57269233/625000000) := imul_nn (175147399/2000000000) (57269233/625000000) hp18 hs18 (by norm_num)
  have hS18 : (456948711/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (781369291/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3254171507/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3947126667/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp349 rp350 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt210.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt210.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt210.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt210.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1716161849/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-844265829/5000000000) := imul_px (-1716161849/10000000000) (-844265829/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-214069339/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-97565333/2500000000) := imul_px (-214069339/5000000000) (-97565333/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-802264427/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-31448269/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2826032829/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (711373067/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (51103437/10000000000) (329053769/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (39415430531/10000000000) (24815995877/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-32607075131/10000000000) (-16041050751/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (6859458837/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17878944021/10000000000) := iadd (6859458837/10000000000) (17878944021/10000000000) (iadd (2466658373/625000000) (49961045523/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1119468343/1000000000) (-438617361/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-364717637/2500000000) (-287018959/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-4067317441/5000000000) (-1853741327/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1315821143/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (3919517993/5000000000) := isub (-1315821143/5000000000) (3919517993/5000000000) (isub (-5023303797/5000000000) (-18474931/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (342982993/5000000000) (703894509/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-597418607/1000000000) (-272153923/500000000) hT hi19 (by norm_num)
  have hY := iadd (-1322055021/2500000000) (-4739183951/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11973538877/5000000000) (-471007991/200000000) hT hr19 (by norm_num)
  have v2 := imul_nx (79271833/5000000000) (35120751/2000000000) hM hi19 (by norm_num)
  have hYI := isub (-24122681509/10000000000) (-1481808951/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-487384168059/2500000000) (-1947658424377/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25061492919/10000000000) (26163482667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (328868290853/10000000000) (83643011503/2500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1120159889/10000000000) (-24451329/250000000) hwi hi19 (by norm_num)
  have hZ := iadd (81937032741/2500000000) (83398498213/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-112251927/250000000) (-4231712419/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (76009577097/10000000000) (83467205357/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-87957282437/10000000000) (-20060322379/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5333271307/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (21986185611/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8837051767/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (19548441261/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5333271307/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8837051767/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (151/256) (19/32) (57155/4096) (1477153/8388608) (5333271307/5000000000) (8837051767/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c79
end EM

#print axioms EM.RB2_H_c79.tile0
#print axioms EM.RB2_H_c79.tile1
#print axioms EM.RB2_H_c79.tile2
#print axioms EM.RB2_H_c79.tile3
#print axioms EM.RB2_H_c79.tile4
#print axioms EM.RB2_H_c79.tile5
#print axioms EM.RB2_H_c79.tile6
#print axioms EM.RB2_H_c79.tile7
#print axioms EM.RB2_H_c79.tile8
#print axioms EM.RB2_H_c79.tile9
