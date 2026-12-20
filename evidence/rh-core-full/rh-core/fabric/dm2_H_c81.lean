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
namespace RB2_H_c81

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

theorem pt0 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (145/256) 145 256 (11329599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 144 256 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (145/256) 145 256 (4502413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 144 256 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (145/256) 145 256 (3825421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 144 256 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (145/256) 145 256 (3371233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 144 256 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (145/256) 145 256 (3040465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 144 256 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (145/256) 145 256 (2786255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 144 256 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (145/256) 145 256 (1291647/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 144 256 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (145/256) 145 256 (4833155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 144 256 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (145/256) 145 256 (4553165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 144 256 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (145/256) 145 256 (4313883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 144 256 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (145/256) 145 256 (64163/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 144 256 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (145/256) 145 256 (3924417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 144 256 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (145/256) 145 256 (1881549/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 144 256 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (145/256) 145 256 (56545/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 144 256 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (145/256) 145 256 (872245/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 144 256 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (145/256) 145 256 (3371209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 144 256 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (145/256) 145 256 (1631907/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 144 256 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (145/256) 145 256 (1582689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 144 256 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (145/256) 145 256 (3074737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 144 256 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (145/256) 145 256 (1495465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 144 256 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (145/256) 145 256 (2913151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 144 256 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (145/256) 145 256 (177545/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 144 256 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 146 256 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((2:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2832401/4194304) :=
  rpow_hi 2 (by norm_num) (145/256) 145 256 (2832401/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 146 256 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((3:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (9004831/16777216) :=
  rpow_hi 3 (by norm_num) (145/256) 145 256 (9004831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 146 256 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((4:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (7650847/16777216) :=
  rpow_hi 4 (by norm_num) (145/256) 145 256 (7650847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 146 256 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((5:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6742471/16777216) :=
  rpow_hi 5 (by norm_num) (145/256) 145 256 (6742471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 146 256 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((6:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6080935/16777216) :=
  rpow_hi 6 (by norm_num) (145/256) 145 256 (6080935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 146 256 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((7:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5572515/16777216) :=
  rpow_hi 7 (by norm_num) (145/256) 145 256 (5572515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 146 256 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((8:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5166593/16777216) :=
  rpow_hi 8 (by norm_num) (145/256) 145 256 (5166593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 146 256 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((9:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (604145/2097152) :=
  rpow_hi 9 (by norm_num) (145/256) 145 256 (604145/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 146 256 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2276585/8388608) :=
  rpow_hi 10 (by norm_num) (145/256) 145 256 (2276585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 146 256 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (134809/524288) :=
  rpow_hi 11 (by norm_num) (145/256) 145 256 (134809/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 146 256 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((12:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (4106437/16777216) :=
  rpow_hi 12 (by norm_num) (145/256) 145 256 (4106437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 146 256 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1962211/8388608) :=
  rpow_hi 13 (by norm_num) (145/256) 145 256 (1962211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 146 256 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((14:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3763103/16777216) :=
  rpow_hi 14 (by norm_num) (145/256) 145 256 (3763103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 146 256 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((15:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3618885/16777216) :=
  rpow_hi 15 (by norm_num) (145/256) 145 256 (3618885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 146 256 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((16:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3488985/16777216) :=
  rpow_hi 16 (by norm_num) (145/256) 145 256 (3488985/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 146 256 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((17:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1685607/8388608) :=
  rpow_hi 17 (by norm_num) (145/256) 145 256 (1685607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 146 256 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((18:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3263819/16777216) :=
  rpow_hi 18 (by norm_num) (145/256) 145 256 (3263819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 146 256 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((19:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3165383/16777216) :=
  rpow_hi 19 (by norm_num) (145/256) 145 256 (3165383/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 146 256 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((20:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1537371/8388608) :=
  rpow_hi 20 (by norm_num) (145/256) 145 256 (1537371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 146 256 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((21:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2990935/16777216) :=
  rpow_hi 21 (by norm_num) (145/256) 145 256 (2990935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (73/128) 146 256 (719547/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((22:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (728289/4194304) :=
  rpow_hi 22 (by norm_num) (145/256) 145 256 (728289/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (145/256) 145 256 (693265/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 144 256 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (73/128) 146 256 (2806139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((23:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2840725/16777216) :=
  rpow_hi 23 (by norm_num) (145/256) 145 256 (2840725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (147/256) 147 256 (2817103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 146 256 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (147/256) 147 256 (8927869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 146 256 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (147/256) 147 256 (7568427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 146 256 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (147/256) 147 256 (6658219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 146 256 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (147/256) 147 256 (5996401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 146 256 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (147/256) 147 256 (5488435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 146 256 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (147/256) 147 256 (1270833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 146 256 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (147/256) 147 256 (2375449/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 146 256 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (147/256) 147 256 (4471991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 146 256 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (147/256) 147 256 (1058455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 146 256 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (147/256) 147 256 (4027481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 146 256 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (147/256) 147 256 (3846559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 146 256 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (147/256) 147 256 (1843153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 146 256 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (147/256) 147 256 (3543121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 146 256 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (147/256) 147 256 (1707109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 146 256 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (147/256) 147 256 (25761/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 146 256 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (147/256) 147 256 (3190939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 146 256 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (147/256) 147 256 (1546697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 146 256 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (147/256) 147 256 (3003611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 146 256 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (147/256) 147 256 (2920629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 146 256 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (147/256) 147 256 (710911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 146 256 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1308389713/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6520011897/10000000000) := imul_px (-1308389713/2000000000) (-6520011897/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-352636221/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1742612817/10000000000) := imul_px (-352636221/2000000000) (-1742612817/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (691610287/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3479988103/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-352636221/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1742612817/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5058750553/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-157190087/312500000) := imul_px (-5058750553/10000000000) (-157190087/312500000) hp3 hc3 (by norm_num)
  have hi3 : (926784341/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1880520299/10000000000) := imul_nn (926784341/5000000000) (1880520299/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-800349559/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1550094681/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (90387577/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (68953741/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (788387449/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (496799299/1250000000) := imul_nn (788387449/2000000000) (496799299/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2273850569/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2305289423/10000000000) := imul_nn (2273850569/10000000000) (2305289423/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2341238127/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2424299711/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1182119073/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (488639381/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1776377673/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3519395027/10000000000) := imul_px (-1776377673/5000000000) (-3519395027/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1952554451/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-240009731/1250000000) := imul_px (-1952554451/10000000000) (-240009731/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1211517219/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-273773829/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (82336739/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (523119057/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (225503187/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3635489747/10000000000) := imul_nn (225503187/625000000) (3635489747/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-347519189/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-322803723/10000000000) := imul_px (-347519189/10000000000) (-322803723/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2396533773/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2540394431/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (32082253/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100157667/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-158849413/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1556993053/10000000000) := imul_px (-158849413/1000000000) (-1556993053/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2923522521/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (184771221/625000000) := imul_nn (2923522521/10000000000) (184771221/625000000) hp7 hs7 (by norm_num)
  have hS7 : (808039643/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (491700689/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2987687027/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (315665487/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2200555021/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1083487733/5000000000) := imul_px (-2200555021/10000000000) (-1083487733/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-275743003/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2172359613/10000000000) := imul_px (-275743003/1250000000) (-2172359613/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-696257689/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-147946761/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (781743003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (984295257/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (544890329/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (442513639/2000000000) := imul_nn (544890329/2500000000) (442513639/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1899981439/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-29176767/156250000) := imul_px (-1899981439/10000000000) (-29176767/156250000) hp9 hs9 (by norm_num)
  have hS9 : (393522969/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1028994107/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-279559609/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-883017831/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1953716331/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (993197087/5000000000) := imul_nn (1953716331/10000000000) (993197087/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (74725033/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1900711651/10000000000) := imul_nn (74725033/400000000) (1900711651/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2740762269/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3015388281/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (749887389/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50884691/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-654369713/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-159797169/1250000000) := imul_px (-654369713/5000000000) (-159797169/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2220467091/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2251981327/10000000000) := imul_nn (2220467091/10000000000) (2251981327/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1432022843/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1737010929/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (37129431/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3269675147/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2437692231/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2410575639/10000000000) := imul_px (-2437692231/10000000000) (-2410575639/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-42839399/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-50449573/1250000000) := imul_px (-42839399/1000000000) (-50449573/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-251417347/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-67356471/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (254196049/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2866078563/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-668056293/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-641411989/10000000000) := imul_px (-668056293/10000000000) (-641411989/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2272153027/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2243683663/10000000000) := imul_px (-2272153027/10000000000) (-2243683663/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1673725681/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1314976699/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (269807463/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6223949/100000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (763547127/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (311584103/2000000000) := imul_nn (763547127/5000000000) (311584103/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-33197803/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-203617003/1250000000) := imul_px (-33197803/200000000) (-203617003/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-146631427/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (30367977/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1390082687/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-251635281/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2132436817/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2158091101/10000000000) := imul_nn (2132436817/10000000000) (2158091101/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (152471579/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (328189359/10000000000) := imul_nn (152471579/5000000000) (328189359/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (198580539/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2401034917/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1085139529/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-135670353/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (257045191/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (528456017/5000000000) := imul_nn (257045191/2500000000) (528456017/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (898834459/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1827346059/10000000000) := imul_nn (898834459/5000000000) (1827346059/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1506993077/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3457946951/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (712529389/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (574497147/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-131688399/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-158198873/2500000000) := imul_px (-131688399/2000000000) (-158198873/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (950477889/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1928406081/10000000000) := imul_nn (950477889/5000000000) (1928406081/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2355544159/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2825151459/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2613485167/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (24619203/80000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-444642463/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1750262147/10000000000) := imul_px (-444642463/2500000000) (-1750262147/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (6654569/80000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (858832253/10000000000) := imul_nn (6654569/80000000) (858832253/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (576974307/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (33590291/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (861326573/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (984058157/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-113826777/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1794743593/10000000000) := imul_px (-113826777/625000000) (-1794743593/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-147153567/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-112840829/2000000000) := imul_px (-147153567/2500000000) (-112840829/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-9954033/80000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-719854281/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (357086503/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3372028483/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-969903361/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-942808857/10000000000) := imul_px (-969903361/10000000000) (-942808857/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1590097393/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-780995077/5000000000) := imul_px (-1590097393/10000000000) (-780995077/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1107078743/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-831331569/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1266594631/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1810038329/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (116906883/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (255196511/10000000000) := imul_nn (116906883/5000000000) (255196511/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1788505007/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-220600921/1250000000) := imul_px (-1788505007/10000000000) (-220600921/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-49508593/250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1407466627/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-65238797/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (45230961/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (611491667/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1250648801/10000000000) := imul_nn (611491667/5000000000) (1250648801/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-623795953/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1219931887/10000000000) := imul_px (-623795953/5000000000) (-1219931887/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-378680193/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-78408913/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-884751141/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-587350463/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (67995229/10000000000) (331345169/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-98928829/40000000) (-4103709851/2500000000) hT hI22 (by norm_num)
  have e3 := icmul (6726408337/2500000000) (13757136811/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (2241421327/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (11430779387/10000000000) := iadd (2241421327/10000000000) (11430779387/10000000000) (iadd (-24664212021/10000000000) (-3216698847/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2646393031/2500000000) (-1095657359/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (509342979/10000000000) (774157249/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-6861755483/2500000000) (-13419250757/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (15478772141/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (4949272847/2000000000) := isub (15478772141/10000000000) (4949272847/2000000000) (isub (-11359729373/10000000000) (-2700657697/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-547158851/10000000000) (-530277929/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-17437503131/10000000000) (-3409376049/2000000000) hT hi22 (by norm_num)
  have hY := iadd (-8992330991/5000000000) (-8788579087/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3417904009/2000000000) (8740114567/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (528954841/10000000000) (545821459/10000000000) hM hi22 (by norm_num)
  have hYI := isub (8271849293/5000000000) (16951274293/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956023389251/10000000000) (-488765776157/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3493408203/2000000000) (3712621689/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-4892596613/200000000) (-239100959387/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-463183677/2000000000) (-213086003/1000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-49389149807/2000000000) (-241231819417/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (427238001/2000000000) (580398233/2500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (238504382243/10000000000) (122015947419/5000000000) hw hi22 (by norm_num)
  have hZI := isub (-241895704833/10000000000) (-236182789311/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10094599849/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (19509353487/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (760857923/1250000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (3115976633/2000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10094599849/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (760857923/1250000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (9/16) (145/256) (114499/8192) (2948543/16777216) (10094599849/10000000000) (760857923/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-653794013/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1628855471/2500000000) := imul_px (-653794013/1000000000) (-1628855471/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-89007959/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-878758097/5000000000) := imul_px (-89007959/500000000) (-878758097/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (346205987/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (871144529/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-89007959/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-878758097/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt64.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2532610793/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5036315389/10000000000) := imul_px (-2532610793/5000000000) (-5036315389/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (917983077/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1863619217/10000000000) := imul_nn (917983077/5000000000) (1863619217/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-400790429/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1551737273/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27903487/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (106103023/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1965978839/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (99104367/250000000) := imul_nn (1965978839/5000000000) (99104367/250000000) hp4 hc4 (by norm_num)
  have hi4 : (2291429143/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (23224539/100000000) := imul_nn (2291429143/10000000000) (23224539/100000000) hp4 hs4 (by norm_num)
  have hS4 : (1164397981/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2412437407/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2347236117/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2428556923/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-885548801/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3509053517/10000000000) := imul_px (-885548801/2500000000) (-3509053517/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-985656201/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1939247551/10000000000) := imul_px (-985656201/5000000000) (-1939247551/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-606699621/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-109661611/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (75184743/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (122327343/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3610026211/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3637317333/10000000000) := imul_nn (3610026211/10000000000) (3637317333/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-32605389/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-301814081/10000000000) := imul_px (-32605389/1000000000) (-301814081/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2396626969/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2540701223/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1994793/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (187495291/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1606967709/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-157577757/1000000000) := imul_px (-1606967709/10000000000) (-157577757/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2913561843/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2946216197/10000000000) := imul_nn (2913561843/10000000000) (2946216197/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (39482963/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (964923653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (740857917/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (24482121/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-546373597/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2152005177/10000000000) := imul_px (-546373597/2500000000) (-2152005177/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1110394613/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2187267/10000000) := imul_px (-1110394613/5000000000) (-2187267/10000000) hp8 hs8 (by norm_num)
  have hS8 : (-174479391/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-296770381/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (371321221/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (118305561/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2193144601/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (556614737/2500000000) := imul_nn (2193144601/10000000000) (556614737/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-376802687/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1851013293/10000000000) := imul_px (-376802687/2000000000) (-1851013293/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (797309473/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (64961089/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1141370993/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-180913761/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt71.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (387828329/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (197140497/1000000000) := imul_nn (387828329/2000000000) (197140497/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1883655099/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1915847033/10000000000) := imul_nn (1883655099/10000000000) (1915847033/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1368225559/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1505391197/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (371142053/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (252819557/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1326412747/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-323891589/2500000000) := imul_px (-1326412747/10000000000) (-323891589/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2210151281/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (3587121/16000000) := imul_nn (2210151281/10000000000) (3587121/16000000) hp11 hs11 (by norm_num)
  have hS11 : (1410038371/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (857608019/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2952435387/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3253228853/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2434441069/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-120359023/500000000) := imul_px (-2434441069/10000000000) (-120359023/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-447436673/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-422405299/10000000000) := imul_px (-447436673/10000000000) (-422405299/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-512201349/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-345982211/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1252499357/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1415411777/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt74.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-324436083/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-623063887/10000000000) := imul_px (-324436083/5000000000) (-623063887/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-569338613/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2249195009/10000000000) := imul_px (-569338613/2500000000) (-2249195009/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-104579679/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1315028309/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (113822131/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (116325709/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (308122311/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1571595649/10000000000) := imul_nn (308122311/2000000000) (1571595649/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-65883587/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-808008543/5000000000) := imul_px (-65883587/400000000) (-808008543/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-132663309/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (12828367/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1419445413/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1034388541/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt76.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2129326527/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2155144891/10000000000) := imul_nn (2129326527/10000000000) (2155144891/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (16235179/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (43525737/1250000000) := imul_nn (16235179/500000000) (43525737/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (998331609/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2411712231/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1094741833/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-137236529/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt77.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt77.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt77.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt77.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1012463433/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (208137599/2000000000) := imul_nn (1012463433/10000000000) (208137599/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (903453629/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (918145767/5000000000) := imul_nn (903453629/5000000000) (918145767/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3009126651/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1726200113/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (28486617/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1150108889/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt78.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt78.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt78.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt78.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-135226083/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-325287791/5000000000) := imul_px (-135226083/2000000000) (-325287791/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (473718239/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1922347033/10000000000) := imul_nn (473718239/2500000000) (1922347033/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (583249059/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (700456161/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2607038381/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1536227961/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt79.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt79.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt79.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt79.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-357241957/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-351630599/2000000000) := imul_px (-357241957/2000000000) (-351630599/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (815657599/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (84218449/1000000000) := imul_nn (815657599/10000000000) (84218449/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (546786451/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1043671649/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (171134799/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (978660103/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt80.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt80.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt80.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt80.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-453884323/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-894503297/5000000000) := imul_px (-453884323/2500000000) (-894503297/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-151555589/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-581851197/10000000000) := imul_px (-151555589/2500000000) (-581851197/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1268750841/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-149066989/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (352059203/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (666557843/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt81.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt81.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt81.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt81.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-954595611/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-463623187/5000000000) := imul_px (-954595611/10000000000) (-463623187/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1599439041/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-785587621/5000000000) := imul_px (-1599439041/10000000000) (-785587621/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-555836613/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1672581319/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1217034583/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1761613973/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt82.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt82.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt82.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt82.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (31400567/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (272480291/10000000000) := imul_nn (31400567/1250000000) (272480291/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-446521931/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1762282433/10000000000) := imul_px (-446521931/2500000000) (-1762282433/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-493035479/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-350025257/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-569053141/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-33423/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt83.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt83.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt83.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt83.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (308901373/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1263196011/10000000000) := imul_nn (308901373/2500000000) (1263196011/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-308696129/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1207246837/10000000000) := imul_px (-308696129/2500000000) (-1207246837/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-92067053/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-136905017/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1803837657/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1207915297/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp85 rp86 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt84.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt84.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt84.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt84.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (418046061/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (84781299/500000000) := imul_nn (418046061/2500000000) (84781299/500000000) hp23 hc23 (by norm_num)
  have hi23 : (-53846439/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-247886293/10000000000) := imul_px (-53846439/2000000000) (-247886293/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (46782391/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1558720963/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-518267463/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-145580159/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-340970211/5000000000) (-202845523/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-14490991081/5000000000) (-127172719/62500000) hT hI23 (by norm_num)
  have e3 := icmul (9615059403/2500000000) (1949969877/500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (2199078757/2500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (9123035727/5000000000) := iadd (2199078757/2500000000) (9123035727/5000000000) (iadd (-3707990323/1250000000) (-10376663043/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6538741439/5000000000) (21791269167/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (63122647/1000000000) (906968061/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1238468097/2000000000) (-5701384739/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (4467974889/2500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13676191591/5000000000) := isub (4467974889/2500000000) (13676191591/5000000000) (isub (12170514817/10000000000) (21160042697/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-741836367/10000000000) (-725048637/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3763926559/10000000000) (-692937809/2000000000) hT hi23 (by norm_num)
  have hY := iadd (-2252881463/5000000000) (-2094868841/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23371999969/10000000000) (11852616027/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (107481947/10000000000) (58894543/5000000000) hM hi23 (by norm_num)
  have hYI := isub (23254210883/10000000000) (23597750107/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195694482863/1000000000) (-1955984326749/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2183895111/1250000000) (1856748581/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-165912324643/5000000000) (-32707661727/1000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-499896497/10000000000) (-43308613/1000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-332324545783/10000000000) (-1637548517/50000000) g1 g2 (by norm_num)
  have g3 := imul_nn (730374999/2500000000) (3148351133/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (6060771299/1250000000) (52687255171/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-1990630207/400000000) (-45337819259/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9687109427/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (19312323557/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2946356897/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (389025257/250000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9687109427/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2946356897/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (9/16) (145/256) (57263/4096) (718933/4194304) (9687109427/10000000000) (2946356897/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6524259889/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6502381921/10000000000) := imul_px (-6524259889/10000000000) (-6502381921/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-879206833/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-434475207/2500000000) := imul_px (-879206833/5000000000) (-434475207/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3475740111/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3497618079/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-879206833/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-434475207/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5037087593/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2504271333/5000000000) := imul_px (-5037087593/10000000000) (-2504271333/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (92281561/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (374493479/2000000000) := imul_nn (92281561/500000000) (374493479/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-780673741/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1510924587/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (43608777/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (134566567/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3920648489/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3952930547/10000000000) := imul_nn (3920648489/10000000000) (3952930547/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (565392613/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2292839633/10000000000) := imul_nn (565392613/2500000000) (2292839633/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2359301007/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (61050149/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1174394003/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (12137031/50000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3530489993/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1748669237/5000000000) := imul_px (-3530489993/10000000000) (-1748669237/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1940317663/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-381608889/2000000000) := imul_px (-1940317663/10000000000) (-381608889/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-585594493/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-527666257/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (408470343/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (103872351/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (447860789/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (722026729/2000000000) := imul_nn (447860789/1250000000) (722026729/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-17254769/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-320552299/10000000000) := imul_px (-17254769/500000000) (-320552299/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1205848663/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2554801131/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (63374963/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (12425591/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1576465217/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-386300739/2500000000) := imul_px (-1576465217/10000000000) (-386300739/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2901384583/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1466976289/5000000000) := imul_nn (2901384583/10000000000) (1466976289/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (835232109/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (40383927/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1482379773/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1566381017/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2182752379/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2149444927/10000000000) := imul_px (-2182752379/10000000000) (-2149444927/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-437619557/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2154785517/10000000000) := imul_px (-437619557/2000000000) (-2154785517/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-134752027/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-35620211/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (776661761/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (977976517/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1080467199/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1096829617/5000000000) := imul_nn (1080467199/5000000000) (1096829617/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-941871947/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1851354699/10000000000) := imul_px (-941871947/5000000000) (-1851354699/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (50838383/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (526906241/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1107082133/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-436689091/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1936222343/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (393721551/2000000000) := imul_nn (1936222343/10000000000) (393721551/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (231424779/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (376738489/2000000000) := imul_nn (231424779/1250000000) (376738489/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2749636471/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3022420237/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (744316099/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1010314263/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1296538007/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-633229421/5000000000) := imul_px (-1296538007/10000000000) (-633229421/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (549941333/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1115493017/5000000000) := imul_nn (549941333/2500000000) (1115493017/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (45409327/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (351192279/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2944081431/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3241300297/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2414144773/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2387290143/10000000000) := imul_px (-2414144773/10000000000) (-2387290143/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-212127909/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-12490561/312500000) := imul_px (-212127909/5000000000) (-12490561/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-961046309/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-157832187/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2519825613/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (568320469/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-66139619/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-63501751/1000000000) := imul_px (-66139619/1000000000) (-63501751/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-562375271/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-222131553/1000000000) := imul_px (-562375271/2500000000) (-222131553/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1622442499/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-633173129/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (270324529/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (124057363/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1511432511/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (96371413/625000000) := imul_nn (1511432511/10000000000) (96371413/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-32857329/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-8061149/50000000) := imul_px (-32857329/200000000) (-8061149/50000000) hp14 hs14 (by norm_num)
  have hS14 : (-27752497/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5511927/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1372541921/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-198388597/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2109998053/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (533845599/2500000000) := imul_nn (2109998053/10000000000) (533845599/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (60346873/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (162367979/5000000000) := imul_nn (60346873/2000000000) (162367979/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (399797613/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1205489373/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-267701889/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-667207027/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1017105287/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (52276343/500000000) := imul_nn (1017105287/10000000000) (52276343/500000000) hp16 hc16 (by norm_num)
  have hi16 : (1778304579/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (451915421/2500000000) := imul_nn (1778304579/10000000000) (451915421/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (377011669/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1728252803/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (707497023/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1140454657/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-130239017/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-156457667/2500000000) := imul_px (-130239017/2000000000) (-156457667/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (470008257/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1907181757/10000000000) := imul_nn (470008257/2500000000) (1907181757/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2364898267/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1415337469/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2587530051/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1523818207/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-879300913/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-432652967/2500000000) := imul_px (-879300913/5000000000) (-432652967/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (205620557/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (212297533/2500000000) := imul_nn (205620557/2500000000) (212297533/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (606296441/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (110006307/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3410012279/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1948413273/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1800401473/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-887109527/5000000000) := imul_px (-1800401473/10000000000) (-887109527/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-581883073/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-278875977/5000000000) := imul_px (-581883073/10000000000) (-278875977/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-149263129/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-42134749/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1414064603/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (104346081/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-479309693/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-931840369/10000000000) := imul_px (-479309693/5000000000) (-931840369/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-314319601/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1543818209/10000000000) := imul_px (-314319601/2000000000) (-1543818209/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1076362209/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1605996353/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1256531201/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1795256383/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (115524801/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (252179481/10000000000) := imul_nn (115524801/5000000000) (252179481/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-441840157/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-871971841/5000000000) := imul_px (-441840157/2500000000) (-871971841/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-30026169/156250000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-169227109/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-510829427/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (51312701/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (302076339/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1235639113/10000000000) := imul_nn (302076339/2500000000) (1235639113/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-616309453/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1205290531/10000000000) := imul_px (-616309453/5000000000) (-1205290531/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-35668473/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-118177759/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1743448333/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-115397783/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (10155901/2000000000) (15465627/500000000) hM hS22 (by norm_num)
  have e2 := imul_px (-12184026531/5000000000) (-1612526247/1000000000) hT hI22 (by norm_num)
  have e3 := icmul (3322839729/1250000000) (13592030243/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (90617771/400000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (2842027639/2500000000) := iadd (90617771/400000000) (2842027639/2500000000) (iadd (-24317273557/10000000000) (-1581594993/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9970714087/10000000000) (-165137261/1000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (61981231/1250000000) (755948301/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-6779403983/2500000000) (-13258195841/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (7894864647/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (12485196737/5000000000) := isub (7894864647/5000000000) (12485196737/5000000000) (isub (-2681665597/2500000000) (-1073611229/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-535765397/10000000000) (-519193707/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-17228226577/10000000000) (-1052642957/625000000) hT hi22 (by norm_num)
  have hY := iadd (-8881995987/5000000000) (-17361481019/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1688441537/1000000000) (3454087959/2000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (20715931/400000000) (267227927/5000000000) hM hi22 (by norm_num)
  have hYI := isub (4087489879/2500000000) (209406769/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956018201263/10000000000) (-12219111979/62500000) hm hsq (by norm_num)
  have hwi := imul_nn (18558731079/10000000000) (1228441/625000) hT h2s (by norm_num)
  have g1 := imul_py (-241693259523/10000000000) (-59057673799/2500000000) hw hr22 (by norm_num)
  have g2 := imul_px (-2422719363/10000000000) (-2236866283/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-122057989443/5000000000) (-238467561479/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (280307677/1250000000) (2428655597/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (29455159931/1250000000) (7534453173/312500000) hw hi22 (by norm_num)
  have hZI := isub (-5971501003/250000000) (-233212623851/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2004300609/2000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (9673410163/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3254342827/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (7956016283/5000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2004300609/2000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3254342827/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (145/256) (73/128) (114499/8192) (728289/4194304) (2004300609/2000000000) (3254342827/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6520262293/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3248902159/5000000000) := imul_px (-6520262293/10000000000) (-3248902159/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-887672917/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-876381953/5000000000) := imul_px (-887672917/5000000000) (-876381953/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3479737707/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1751097841/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-887672917/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-876381953/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt64.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1260882729/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-250737429/500000000) := imul_px (-1260882729/2500000000) (-250737429/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1828104071/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (57988709/312500000) := imul_nn (1828104071/10000000000) (57988709/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-1563793209/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-756276449/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (52758237/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51437391/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1955361409/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3942766027/10000000000) := imul_nn (1955361409/5000000000) (3942766027/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (569763523/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2309911413/10000000000) := imul_nn (569763523/2500000000) (2309911413/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2346929609/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2430213129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2331812329/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (482557239/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-27499969/78125000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-217941361/625000000) := imul_px (-27499969/78125000) (-217941361/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1958958057/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1927094009/10000000000) := imul_px (-1958958057/10000000000) (-1927094009/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1173066423/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1056848647/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (728231/19531250) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (242846093/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1792423877/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (902987121/2500000000) := imul_nn (1792423877/5000000000) (902987121/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-323779793/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-299709051/10000000000) := imul_px (-323779793/10000000000) (-299709051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2411781331/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2555099837/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (49074479/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37196627/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-199349863/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-156384523/1000000000) := imul_px (-199349863/1250000000) (-156384523/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2891499331/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2923905897/10000000000) := imul_nn (2891499331/10000000000) (2923905897/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (816982427/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (991254607/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (294057381/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (388736129/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-541953397/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1067297873/5000000000) := imul_px (-541953397/2500000000) (-1067297873/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-275352861/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-433914461/2000000000) := imul_px (-275352861/1250000000) (-433914461/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1350831161/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1143341139/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (368875461/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (940316727/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1087200799/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1103715637/5000000000) := imul_nn (1087200799/5000000000) (1103715637/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-373582471/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-367038841/2000000000) := imul_px (-373582471/2000000000) (-367038841/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (823570437/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (212818027/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1130161433/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-447438739/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt71.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (960889081/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1953752767/10000000000) := imul_nn (960889081/5000000000) (1953752767/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1866788453/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1898692303/10000000000) := imul_nn (1866788453/10000000000) (1898692303/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2745348599/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1508921451/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (36831351/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (40152593/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-8212791/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-128348759/1000000000) := imul_px (-8212791/62500000) (-128348759/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1094772849/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2221048849/10000000000) := imul_nn (1094772849/5000000000) (2221048849/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1431302039/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (108397207/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1463086359/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1612431837/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-301365627/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2383927761/10000000000) := imul_px (-301365627/1250000000) (-2383927761/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-221557277/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-20916249/500000000) := imul_px (-221557277/5000000000) (-20916249/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-979622977/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-649572449/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (620764541/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1403269347/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt74.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-642403317/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-616852327/10000000000) := imul_px (-642403317/10000000000) (-616852327/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1127325327/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-556692983/2500000000) := imul_px (-1127325327/5000000000) (-556692983/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-811013147/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-158303097/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (22840751/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (289883381/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (76240559/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (155547749/1000000000) := imul_nn (76240559/500000000) (155547749/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-203774657/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-799721679/5000000000) := imul_px (-203774657/1250000000) (-799721679/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-48607557/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (144526357/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-700894873/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-254919149/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt76.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2106920491/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (533116797/2500000000) := imul_nn (2106920491/10000000000) (533116797/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (321286857/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (86135467/2500000000) := imul_nn (321286857/10000000000) (86135467/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2009705377/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1210759951/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1080502889/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-84391841/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt77.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt77.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt77.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt77.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (500778631/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (257369397/2500000000) := imul_nn (500778631/5000000000) (257369397/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (357488681/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1816510797/10000000000) := imul_nn (357488681/2000000000) (1816510797/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3011262639/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (345099749/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (176735129/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1141376069/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt78.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt78.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt78.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt78.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-668688823/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-643415063/10000000000) := imul_px (-668688823/10000000000) (-643415063/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (468504289/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (475297349/2500000000) := imul_nn (468504289/2500000000) (475297349/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (292821727/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2807582427/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (322619709/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (608513093/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt79.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt79.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt79.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt79.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-353231197/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-13907313/80000000) := imul_px (-353231197/2000000000) (-13907313/80000000) hp18 hc18 (by norm_num)
  have hi18 : (806500171/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (416364637/5000000000) := imul_nn (806500171/10000000000) (416364637/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (576417831/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (534584151/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3387457843/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3875294739/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt80.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt80.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt80.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt80.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-224346927/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1768547663/10000000000) := imul_px (-224346927/1250000000) (-1768547663/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-2996449/50000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-115039439/2000000000) := imul_px (-2996449/50000000) (-115039439/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-243671517/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-699379361/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2788168043/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (412512193/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt81.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt81.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt81.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt81.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-943489729/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-916458937/10000000000) := imul_px (-943489729/10000000000) (-916458937/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1580830971/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-38822411/250000000) := imul_px (-1580830971/10000000000) (-38822411/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1080923657/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-807919149/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (75458567/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (109200069/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt82.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt82.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt82.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt82.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (248234777/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (269258927/10000000000) := imul_nn (248234777/10000000000) (269258927/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-882485961/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-870724299/5000000000) := imul_px (-882485961/5000000000) (-870724299/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1913612537/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1346579371/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-11152697/200000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2876253/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt83.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt83.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt83.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt83.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (610388013/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (624017869/5000000000) := imul_nn (610388013/5000000000) (624017869/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-152495653/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-47710309/400000000) := imul_px (-152495653/1250000000) (-47710309/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-692836511/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-98543633/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-888800037/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1187005219/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (42342967/10000000000) (300409581/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-24851248301/10000000000) (-663627493/400000000) hT hI22 (by norm_num)
  have e3 := icmul (6714268143/2500000000) (6864196559/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (1024083619/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (2791627123/2500000000) := iadd (1024083619/5000000000) (2791627123/2500000000) (iadd (-12404452667/5000000000) (-1018142359/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4843005021/5000000000) (-1377337333/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (102008261/2000000000) (770756283/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-1677452183/625000000) (-524813399/200000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (126271229/80000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (2495185629/1000000000) := isub (126271229/80000000) (2495185629/1000000000) (isub (-418270653/400000000) (-943689319/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-33821281/625000000) (-262276099/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-2131923481/1250000000) (-16671089691/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-2199566043/1250000000) (-17195641889/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17062699487/10000000000) (8723909969/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (128128271/2500000000) (528969297/10000000000) hM hi22 (by norm_num)
  have hYI := isub (1653373019/1000000000) (8467653427/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978469820321/5000000000) (-1955979138761/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4640777111/2500000000) (19659690857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-477017697/19531250) (-47756248799/2000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-2398413917/10000000000) (-2214129099/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-246631474781/10000000000) (-120497686547/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (90645591/400000000) (2453599679/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (233300922769/10000000000) (119369915353/5000000000) hw hi22 (by norm_num)
  have hZI := isub (-236473690931/10000000000) (-23084732309/1000000000) g3 g4 (by norm_num)
  have hPR2 : (194235561/200000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (19051911403/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (160512913/250000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (15810569517/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (194235561/200000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (160512913/250000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (145/256) (73/128) (57263/4096) (728289/4194304) (194235561/200000000) (160512913/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3267139069/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3256074993/5000000000) := imul_px (-3267139069/5000000000) (-3256074993/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-224019467/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-221375739/1250000000) := imul_px (-224019467/1250000000) (-221375739/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1732860931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1743925007/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-224019467/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-221375739/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt130.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1268100317/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5043509759/10000000000) := imul_px (-1268100317/2500000000) (-5043509759/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1816207603/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (230486349/1250000000) := imul_nn (1816207603/10000000000) (230486349/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-803339703/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-311131949/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (24051867/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (911061/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1960681299/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1977209349/5000000000) := imul_nn (1960681299/5000000000) (1977209349/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2308047139/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2340493521/10000000000) := imul_nn (2308047139/10000000000) (2340493521/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (289335399/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2398758953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1166049503/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2413378401/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt132.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3531530339/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-874653319/2500000000) := imul_px (-3531530339/10000000000) (-874653319/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-199001489/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1958359911/10000000000) := imul_px (-199001489/1000000000) (-1958359911/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1216847147/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1099854323/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (85521029/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (45501849/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt133.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt133.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (225742201/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3639022313/10000000000) := imul_nn (225742201/625000000) (3639022313/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-152290347/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-56162159/2000000000) := imul_px (-152290347/5000000000) (-56162159/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2395028069/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (253916799/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18751711/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (34841539/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt134.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-81274903/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-199297223/1250000000) := imul_px (-81274903/500000000) (-199297223/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1451710021/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (73400949/250000000) := imul_nn (1451710021/5000000000) (73400949/250000000) hp7 hs7 (by norm_num)
  have hS7 : (769530009/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (472395103/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (367615433/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (622049131/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt135.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt135.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt135.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt135.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-67822781/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-427387389/2000000000) := imul_px (-67822781/312500000) (-427387389/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2235529107/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-550518429/2500000000) := imul_px (-2235529107/10000000000) (-550518429/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1400798983/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1192146739/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (705394357/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (908171939/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt136.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt136.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2205892123/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (279892407/1250000000) := imul_nn (2205892123/10000000000) (279892407/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-186881179/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-917958209/5000000000) := imul_px (-186881179/1000000000) (-917958209/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (40254657/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1046992517/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1163417433/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-927744479/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt137.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (962450331/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (122357209/625000000) := imul_nn (962450331/5000000000) (122357209/625000000) hp10 hc10 (by norm_num)
  have hi10 : (948813631/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (193041491/1000000000) := imul_nn (948813631/5000000000) (193041491/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1364996901/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3004707861/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (734209829/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1002670431/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt138.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-672416297/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-262802093/2000000000) := imul_px (-672416297/5000000000) (-262802093/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1099599761/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1115493071/5000000000) := imul_nn (1099599761/5000000000) (1115493071/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (173145151/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (422674349/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2933409351/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3233656573/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt139.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1215383067/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1201735313/5000000000) := imul_px (-1215383067/5000000000) (-1201735313/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-467328919/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-22133459/500000000) := imul_px (-467328919/10000000000) (-22133459/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-522802463/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-71277323/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (154130027/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2790987393/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt140.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt140.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt140.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt140.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-25202627/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-302127099/5000000000) := imul_px (-25202627/400000000) (-302127099/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2282520097/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2254429629/10000000000) := imul_px (-2282520097/10000000000) (-2254429629/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1675670601/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-329256857/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (36712067/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (134139441/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt141.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt141.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1555027601/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1585736509/10000000000) := imul_nn (1555027601/10000000000) (1585736509/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1633200721/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-801213757/5000000000) := imul_px (-1633200721/10000000000) (-801213757/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-120643/10000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (268709081/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-724820193/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4263479/40000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt142.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt142.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt142.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt142.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2126265677/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (538032191/2500000000) := imul_nn (2126265677/10000000000) (538032191/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (343723369/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (366812963/10000000000) := imul_nn (343723369/10000000000) (366812963/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2005622677/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (484167569/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1105917017/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-699056787/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt143.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt143.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt143.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt143.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (124467537/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1023523589/10000000000) := imul_nn (124467537/1250000000) (1023523589/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1816475663/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1845611913/10000000000) := imul_nn (1816475663/10000000000) (1845611913/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3001362973/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1722180717/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (355279323/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (573277563/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt144.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt144.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt144.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt144.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-17343989/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-334150379/5000000000) := imul_px (-17343989/250000000) (-334150379/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (472157451/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1916119739/10000000000) := imul_nn (472157451/2500000000) (1916119739/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2307603413/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (694015169/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (51983769/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (612534973/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt145.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt145.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt145.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt145.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1794259051/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-883061243/5000000000) := imul_px (-1794259051/10000000000) (-883061243/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (79820071/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (824952401/10000000000) := imul_nn (79820071/1000000000) (824952401/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (256672181/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (100993819/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (84934729/250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1943813633/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-452435101/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1783031373/10000000000) := imul_px (-452435101/2500000000) (-1783031373/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-623976547/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-11984817/200000000) := imul_px (-623976547/10000000000) (-11984817/200000000) hp19 hs19 (by norm_num)
  have hS19 : (-648198021/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-773093183/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2773412613/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (205524151/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-938196191/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-91103699/1000000000) := imul_px (-938196191/10000000000) (-91103699/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-25139787/156250000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-790397543/5000000000) := imul_px (-25139787/156250000) (-790397543/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2234592233/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1684130173/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (232893249/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (170759133/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt148.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt148.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt148.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt148.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (269231459/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (58162033/2000000000) := imul_nn (269231459/10000000000) (58162033/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1783396321/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-439854901/2500000000) := imul_px (-1783396321/10000000000) (-439854901/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-982680387/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-174165001/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-154732519/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-25914137/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt149.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt149.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt149.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt149.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1247968947/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (51029603/400000000) := imul_nn (1247968947/10000000000) (51029603/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-610990347/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-597151201/5000000000) := imul_px (-610990347/5000000000) (-597151201/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-717391827/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-117579933/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-184091077/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-311532669/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp85 rp86 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt150.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt150.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt150.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt150.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (837421623/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1698090521/10000000000) := imul_nn (837421623/5000000000) (1698090521/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-251724413/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-115416541/5000000000) := imul_px (-251724413/10000000000) (-115416541/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (957451419/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (395127647/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2092635183/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-738481879/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-691473383/10000000000) (-415144951/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-29262406997/10000000000) (-5162071269/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (19260697329/5000000000) (39056081983/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4283757139/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (4498162989/2500000000) := iadd (4283757139/5000000000) (4498162989/2500000000) (iadd (-1497694019/500000000) (-21063430027/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1338538589/1000000000) (22101102221/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (320201127/5000000000) (915527893/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-5789661499/10000000000) (-2654580443/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17779018883/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13625180733/5000000000) := isub (17779018883/10000000000) (13625180733/5000000000) (isub (12469857997/10000000000) (21460699967/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-742914603/10000000000) (-726201563/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-879998373/2500000000) (-3227098333/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-852581619/2000000000) (-494162487/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5853671191/2500000000) (189962269/80000000) hT hr23 (by norm_num)
  have v2 := imul_nx (100087781/10000000000) (110129431/10000000000) hM hi23 (by norm_num)
  have hYI := isub (23304555333/10000000000) (5911298961/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957866485269/10000000000) (-122306610383/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (17475280761/10000000000) (742874527/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-166231726001/5000000000) (-65550208109/2000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-3652337/78125000) (-403387291/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-166465475569/5000000000) (-82038606959/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (585367119/2000000000) (1576835241/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (45171858917/10000000000) (24642139587/5000000000) hw hi23 (by norm_num)
  have hZI := isub (-46357443579/10000000000) (-8403637687/2000000000) g3 g4 (by norm_num)
  have hPR2 : (9337892663/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (9467570343/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (723557401/1250000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (15445843987/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9337892663/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (723557401/1250000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (9/16) (145/256) (114553/8192) (718933/4194304) (9337892663/10000000000) (723557401/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt151.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt151.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt151.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt151.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6529818487/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3253935963/5000000000) := imul_px (-6529818487/10000000000) (-3253935963/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-903856283/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-893644567/5000000000) := imul_px (-903856283/5000000000) (-893644567/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3470181513/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1746064037/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-903856283/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-893644567/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt152.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt152.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt152.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt152.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-634805187/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-12624801/25000000) := imul_px (-634805187/1250000000) (-12624801/25000000) hp3 hc3 (by norm_num)
  have hi3 : (1799392143/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1826107521/10000000000) := imul_nn (1799392143/10000000000) (1826107521/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1608259983/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-778896163/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8320423/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (38818387/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt153.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt153.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt153.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt153.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (488788163/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (492835537/1250000000) := imul_nn (488788163/1250000000) (492835537/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2327818527/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2359119861/10000000000) := imul_nn (2327818527/10000000000) (2359119861/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2302045321/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (238489197/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (289937263/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (299742281/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt154.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt154.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt154.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt154.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1760380533/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3488074599/10000000000) := imul_px (-1760380533/5000000000) (-3488074599/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2008661389/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1977414361/10000000000) := imul_px (-2008661389/10000000000) (-1977414361/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-243743149/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1103182629/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (62167343/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (420523887/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt155.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt155.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt155.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt155.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3613594519/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1820303973/5000000000) := imul_nn (3613594519/10000000000) (1820303973/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-7078637/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1038999/40000000) := imul_px (-7078637/250000000) (-1038999/40000000) hp6 hs6 (by norm_num)
  have hS6 : (1197439387/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2537425317/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5538247/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (160774137/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt156.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt156.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt156.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt156.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1644228019/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-201581273/1250000000) := imul_px (-1644228019/10000000000) (-201581273/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (2893014341/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (182868037/625000000) := imul_nn (2893014341/10000000000) (182868037/625000000) hp7 hs7 (by norm_num)
  have hS7 : (150130151/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (924775133/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (365088197/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3086662729/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt157.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt157.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt157.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt157.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2155063779/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-424353451/2000000000) := imul_px (-2155063779/10000000000) (-424353451/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1125083561/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-69274217/312500000) := imul_px (-1125083561/5000000000) (-69274217/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-43887907/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-598496061/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (335269227/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (173977557/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt158.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt158.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt158.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt158.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2219553959/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (563122631/2500000000) := imul_nn (2219553959/10000000000) (563122631/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1852281797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-909895417/5000000000) := imul_px (-1852281797/10000000000) (-909895417/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (163028187/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (527749201/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1181743343/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-949903049/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt159.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt159.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt159.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt159.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (955129963/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (38846611/200000000) := imul_nn (955129963/5000000000) (38846611/200000000) hp10 hc10 (by norm_num)
  have hi10 : (478272569/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (486291193/2500000000) := imul_nn (478272569/2500000000) (486291193/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2725400861/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (374728619/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (731346933/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (995261723/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt160.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt160.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt160.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt160.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1361933809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1331436403/10000000000) := imul_px (-1361933809/10000000000) (-1331436403/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2188846311/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (222043317/1000000000) := imul_nn (2188846311/10000000000) (222043317/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (340866763/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1666392549/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (730048311/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3215694893/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt161.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2426942467/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2399576103/10000000000) := imul_px (-2426942467/10000000000) (-2399576103/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1949231/40000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-462784843/10000000000) := imul_px (-1949231/40000000) (-462784843/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-212695083/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-366591777/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1216442747/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (55058201/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt162.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-152592423/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-584030977/10000000000) := imul_px (-152592423/2500000000) (-584030977/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2287886091/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1129867227/5000000000) := imul_px (-2287886091/10000000000) (-1129867227/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1673845107/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1317214531/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (144999403/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (123293899/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt163.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt163.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt163.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt163.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1569319481/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (799879477/5000000000) := imul_nn (1569319481/10000000000) (799879477/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-404796127/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-794357607/5000000000) := imul_px (-404796127/2500000000) (-794357607/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-52262813/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (282544423/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-294837021/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-547769809/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt164.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt164.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt164.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt164.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (84919133/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2149007571/10000000000) := imul_nn (84919133/400000000) (2149007571/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (181170311/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (385771397/10000000000) := imul_nn (181170311/5000000000) (385771397/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2018452699/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1215775997/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1111844483/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-709768221/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt165.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt165.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt165.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt165.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (489252233/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1006701631/10000000000) := imul_nn (489252233/5000000000) (1006701631/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1825651897/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1855009837/10000000000) := imul_nn (1825651897/10000000000) (1855009837/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (599391433/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (27506029/80000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (356903707/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (71577601/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt166.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt166.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt166.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt166.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-711437041/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-342930691/5000000000) := imul_px (-711437041/10000000000) (-342930691/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (941093323/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1909764887/10000000000) := imul_nn (941093323/5000000000) (1909764887/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (571380031/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2752392243/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (129799703/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3055006503/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt167.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt167.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt167.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt167.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-900801239/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1773682309/10000000000) := imul_px (-900801239/5000000000) (-1773682309/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (781860647/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (404095821/5000000000) := imul_nn (781860647/10000000000) (404095821/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (241958823/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (489354967/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3377854707/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (772639629/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt168.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt168.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt168.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt168.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-901886541/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1776883979/10000000000) := imul_px (-901886541/5000000000) (-1776883979/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-641670499/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-616574067/10000000000) := imul_px (-641670499/10000000000) (-616574067/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-329963859/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-159634809/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (171011513/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1623312039/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt169.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt169.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt169.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt169.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-461179229/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-895636773/10000000000) := imul_px (-461179229/5000000000) (-895636773/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-808886341/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-794936581/5000000000) := imul_px (-808886341/5000000000) (-794936581/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1121106947/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-846905409/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (559205763/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (414187729/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt170.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt170.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt170.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt170.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (286397967/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (154107107/5000000000) := imul_nn (286397967/10000000000) (154107107/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-445163937/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-878262099/5000000000) := imul_px (-445163937/2500000000) (-878262099/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1955815927/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-346399151/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-331122111/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-49886641/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt171.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt171.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt171.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt171.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (126020403/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1288147121/10000000000) := imul_nn (126020403/1000000000) (1288147121/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1209048833/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-118123197/1000000000) := imul_px (-1209048833/10000000000) (-118123197/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-695611897/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-97449483/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-374258611/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-320251313/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp85 rp86 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt172.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt172.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt172.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt172.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (167732361/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (340075819/2000000000) := imul_nn (167732361/1000000000) (340075819/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-46837629/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-106878791/5000000000) := imul_px (-46837629/2000000000) (-106878791/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (981711713/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (400732403/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-5263703/25000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-747381417/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp174 rp175 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt173.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt173.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt173.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt173.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (368658997/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (187626257/1250000000) := imul_nn (368658997/2500000000) (187626257/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (365471113/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (2952949/39062500) := imul_nn (365471113/5000000000) (2952949/39062500) hp24 hs24 (by norm_num)
  have hS24 : (2456347701/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (775984917/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-687269487/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-73880789/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-271594721/2000000000) (-106505701/1000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-19225424273/10000000000) (-10331135281/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (1105976991/312500000) (562878771/156250000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (7403932917/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (24628049053/10000000000) := iadd (7403932917/5000000000) (24628049053/10000000000) (iadd (-10291698939/5000000000) (-11396192291/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34348388451/10000000000) (43414234273/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (320342483/10000000000) (300680401/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (1096413339/625000000) (17717694/9765625) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (15604108993/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (12775639183/5000000000) := isub (15604108993/10000000000) (12775639183/5000000000) (isub (33747027649/10000000000) (4309389179/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-6566919/100000000) (-639392947/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (10221145607/10000000000) (5286701507/5000000000) hT hi24 (by norm_num)
  have hY := iadd (9564453707/10000000000) (9934010067/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20620602579/10000000000) (10497176039/5000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-20670643/625000000) (-15846599/500000000) hM hi24 (by norm_num)
  have hYI := isub (20937534559/10000000000) (10662541183/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979394179583/5000000000) (-1957827422767/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8739700317/5000000000) (928812027/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-294016102469/10000000000) (-28870827759/1000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (798527/6250000) (175535011/1250000000) hwi hi24 (by norm_num)
  have hZ := iadd (-292738459269/10000000000) (-143651998751/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1288787661/5000000000) (1394156193/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-148075574437/10000000000) (-35776468363/2500000000) hw hi24 (by norm_num)
  have hZI := isub (72841724387/5000000000) (150863886823/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1103050977/1250000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (4712059719/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2723706559/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (3901586007/2500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1103050977/1250000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2723706559/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (9/16) (145/256) (28645/2048) (2807705/16777216) (1103050977/1250000000) (2723706559/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6516610203/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1623635317/2500000000) := imul_px (-6516610203/10000000000) (-1623635317/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1787309953/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1766217149/10000000000) := imul_px (-1787309953/10000000000) (-1766217149/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3483389797/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (876364683/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1787309953/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1766217149/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt130.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1262669963/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5021912143/10000000000) := imul_px (-1262669963/2500000000) (-5021912143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1808430131/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (367198949/2000000000) := imul_nn (1808430131/10000000000) (367198949/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-313458011/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1516453411/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10560089/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17444399/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3900184957/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (983265683/2500000000) := imul_nn (3900184957/10000000000) (983265683/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2295582341/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (232785361/1000000000) := imul_nn (2295582341/10000000000) (232785361/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1166447451/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2416609321/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2316702519/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1198815603/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt132.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-701879601/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1738343483/5000000000) := imul_px (-701879601/2000000000) (-1738343483/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-395508667/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1946086589/10000000000) := imul_px (-395508667/2000000000) (-1946086589/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1176503103/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-212015529/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (21197449/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (451544617/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt133.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt133.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3586683863/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3613641573/10000000000) := imul_nn (3586683863/10000000000) (3613641573/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-75614091/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-55770451/2000000000) := imul_px (-75614091/2500000000) (-55770451/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (60254519/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (319195491/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1835141/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (86346181/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt134.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-806594467/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-395576149/2500000000) := imul_px (-806594467/5000000000) (-395576149/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2881434327/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (582760947/2000000000) := imul_nn (2881434327/10000000000) (582760947/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (398495913/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (242814833/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2918137147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3086497097/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt135.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt135.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt135.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt135.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2152770881/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2119649413/10000000000) := imul_px (-2152770881/10000000000) (-2119649413/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2217443523/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2184259237/10000000000) := imul_px (-2217443523/10000000000) (-2184259237/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-271155811/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1148390081/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (87586703/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (45111893/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt136.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt136.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1093520089/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1110001607/5000000000) := imul_nn (1093520089/5000000000) (1110001607/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-592909/3200000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1820226351/10000000000) := imul_px (-592909/3200000) (-1820226351/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (831261123/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1071613133/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1152147001/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-917988491/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt137.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (381532939/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (48504643/250000000) := imul_nn (381532939/2000000000) (48504643/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1880635507/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1913129737/10000000000) := imul_nn (1880635507/10000000000) (1913129737/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1369462909/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3011798853/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (364244253/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (497570623/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt138.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1332294677/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-650879871/5000000000) := imul_px (-1332294677/10000000000) (-650879871/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (544674011/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (552546647/2500000000) := imul_nn (544674011/2500000000) (552546647/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1406631141/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1710039111/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (58143691/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1602663917/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt139.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-120364279/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2380253763/10000000000) := imul_px (-120364279/500000000) (-2380253763/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-231407323/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-219196559/5000000000) := imul_px (-231407323/5000000000) (-219196559/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1000654439/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-167553663/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (152773119/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (691733679/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt140.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt140.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt140.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt140.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-124756863/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-598230159/10000000000) := imul_px (-124756863/2000000000) (-598230159/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1412353/6250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1115977183/5000000000) := imul_px (-1412353/6250000) (-1115977183/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-812219377/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1268444811/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11537819/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (10699607/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt141.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt141.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (96192461/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1569473323/10000000000) := imul_nn (96192461/625000000) (1569473323/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-808225373/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1585993159/10000000000) := imul_px (-808225373/5000000000) (-1585993159/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-42679689/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (9407141/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-715922821/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1051012809/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt142.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt142.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt142.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt142.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (42077837/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1064741399/5000000000) := imul_nn (42077837/200000000) (1064741399/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (85026627/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (362953141/10000000000) := imul_nn (85026627/2500000000) (362953141/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (252316559/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (243051131/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-545869567/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-172014917/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt143.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt143.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt143.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt143.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (197002853/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1012498079/10000000000) := imul_nn (197002853/2000000000) (1012498079/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (89845437/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (228216347/1250000000) := imul_nn (89845437/500000000) (228216347/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (3003546737/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3443009389/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (352584803/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (284417777/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt144.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt144.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt144.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt144.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-34306197/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-660945147/10000000000) := imul_px (-34306197/500000000) (-660945147/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1867842719/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (23687883/125000000) := imul_nn (1867842719/10000000000) (23687883/125000000) hp17 hs17 (by norm_num)
  have hS17 : (2317422797/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1391032121/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (102920493/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (758175437/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt145.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt145.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt145.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt145.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1774114881/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-873147071/5000000000) := imul_px (-1774114881/10000000000) (-873147071/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (789239271/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (16313813/200000000) := imul_nn (789239271/10000000000) (16313813/200000000) hp18 hs18 (by norm_num)
  have hS18 : (135826979/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (10357701/100000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (840562899/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1924196199/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt146.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt146.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt146.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt146.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1789044819/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-881320387/5000000000) := imul_px (-1789044819/10000000000) (-881320387/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-616840961/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-592387981/10000000000) := imul_px (-616840961/10000000000) (-592387981/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1245736903/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-363435337/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (549082127/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3256004417/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-927281101/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-900438131/10000000000) := imul_px (-927281101/10000000000) (-900438131/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-198778461/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-97650273/625000000) := imul_px (-198778461/1250000000) (-97650273/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-543254501/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-325461761/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1155182947/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1693600049/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt148.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt148.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt148.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt148.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (53209717/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (287372097/10000000000) := imul_nn (53209717/2000000000) (287372097/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-881156169/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1738619613/10000000000) := imul_px (-881156169/5000000000) (-1738619613/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1906969419/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-334984177/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-607129391/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-11254891/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt149.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt149.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt149.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt149.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1232991097/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (630214627/5000000000) := imul_nn (1232991097/10000000000) (630214627/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-301828767/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1179968647/10000000000) := imul_px (-301828767/2500000000) (-1179968647/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-336989161/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-39753727/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1814444459/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1224988211/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp176 rp177 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt150.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt150.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt150.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt150.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1654454839/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (419354811/2500000000) := imul_nn (1654454839/10000000000) (419354811/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-248660109/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-228023077/10000000000) := imul_px (-248660109/10000000000) (-228023077/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (980476517/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (159791179/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-257888071/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-181626411/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-346422283/5000000000) (-421298503/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-28849465037/10000000000) (-10156712083/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (38052461297/10000000000) (9645160653/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4255075847/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (17845919943/10000000000) := iadd (4255075847/5000000000) (17845919943/10000000000) (iadd (-29542309603/10000000000) (-20734722669/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13707281931/10000000000) (11172216143/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (624340787/10000000000) (894549247/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-5719182507/10000000000) (-5244530771/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (3611452691/2000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13719637003/5000000000) := isub (3611452691/2000000000) (13719637003/5000000000) (isub (3203183171/2500000000) (21720091499/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-727318501/10000000000) (-710898563/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1738571867/5000000000) (-398476729/1250000000) hT hi23 (by norm_num)
  have hY := iadd (-840892447/2000000000) (-779742479/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4625930051/2000000000) (23456226399/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (19595733/2000000000) (10781747/1000000000) hM hi23 (by norm_num)
  have hYI := isub (4604366557/2000000000) (11679123867/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957861297281/10000000000) (-97845028907/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (18567485809/10000000000) (3932865143/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-65683084343/2000000000) (-161880181547/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-244486669/5000000000) (-105845381/2500000000) hwi hi23 (by norm_num)
  have hZ := iadd (-328904395053/10000000000) (-162091872309/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1535953337/5000000000) (1649265919/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (44621849121/10000000000) (48684200359/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-9122458737/2000000000) (-41323317283/10000000000) g3 g4 (by norm_num)
  have hPR2 : (92678253/100000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (18773572277/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3106438827/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (315572709/200000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (92678253/100000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3106438827/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (145/256) (73/128) (114553/8192) (2840725/16777216) (92678253/100000000) (3106438827/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp87 rp88 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt151.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt151.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt151.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt151.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-651216261/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-811284347/1250000000) := imul_px (-651216261/1000000000) (-811284347/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1802824719/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1782456341/10000000000) := imul_px (-1802824719/10000000000) (-1782456341/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (348783739/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (438715653/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1802824719/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1782456341/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp89 rp90 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt152.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt152.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt152.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt152.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1011338843/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5028295331/10000000000) := imul_px (-1011338843/2000000000) (-5028295331/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1791686679/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1818287627/10000000000) := imul_nn (1791686679/10000000000) (1818287627/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-62754273/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1518570107/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-278451/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17915643/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp91 rp92 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt153.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt153.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt153.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt153.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3889187379/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1960695851/5000000000) := imul_nn (3889187379/10000000000) (1960695851/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (289405869/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1173189679/5000000000) := imul_nn (289405869/1250000000) (1173189679/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1160165277/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (480564319/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (144006807/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (595552661/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp93 rp94 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt154.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt154.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt154.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt154.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3498696223/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-54159599/156250000) := imul_px (-3498696223/10000000000) (-54159599/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-79842919/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-982510811/5000000000) := imul_px (-79842919/400000000) (-982510811/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1178365669/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1063392741/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (308035937/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (208594511/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp95 rp96 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt155.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt155.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt155.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt155.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (143535647/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1807608073/5000000000) := imul_nn (143535647/400000000) (1807608073/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-281170653/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-128969051/5000000000) := imul_px (-281170653/10000000000) (-128969051/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1205012753/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (510364681/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6716321/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3981273/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp97 rp98 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt156.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt156.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt156.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt156.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1631777059/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1600438631/10000000000) := imul_px (-1631777059/10000000000) (-1600438631/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1435553711/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2835676/9765625) := imul_nn (1435553711/5000000000) (2835676/9765625) hp7 hs7 (by norm_num)
  have hS7 : (778248447/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (475692387/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1448986353/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (382872893/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp99 rp100 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt157.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt157.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt157.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt157.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-427525833/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-526150611/2500000000) := imul_px (-427525833/2000000000) (-526150611/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-446392623/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1099420767/5000000000) := imul_px (-446392623/2000000000) (-1099420767/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-679690359/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-115321767/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (666009591/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (86414161/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp101 rp102 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt158.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt158.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt158.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt158.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2200585257/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2233240379/10000000000) := imul_nn (2200585257/10000000000) (2233240379/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-18364519/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-902119289/5000000000) := imul_px (-18364519/100000000) (-902119289/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (841204539/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1080022709/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1170442309/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-117512121/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt159.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt159.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt159.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt159.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (118322191/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1924938683/10000000000) := imul_nn (118322191/625000000) (1924938683/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (947980031/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1927747527/10000000000) := imul_nn (947980031/5000000000) (1927747527/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (546871919/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (187810087/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (725517753/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (987650559/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt160.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt160.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt160.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt160.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1349236457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-263804643/2000000000) := imul_px (-1349236457/10000000000) (-263804643/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1084219679/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1099866001/5000000000) := imul_nn (1084219679/5000000000) (1099866001/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (692561569/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1685938177/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2893957111/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3187382561/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp107 rp108 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt161.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt161.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt161.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt161.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2403498849/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-118819843/500000000) := imul_px (-2403498849/10000000000) (-118819843/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-482600487/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-458314469/10000000000) := imul_px (-482600487/10000000000) (-458314469/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1018375711/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-690458683/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (150709789/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (682267023/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt162.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-37767793/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-578208551/10000000000) := imul_px (-37767793/625000000) (-578208551/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2265077299/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-447441261/2000000000) := imul_px (-2265077299/10000000000) (-447441261/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1622660399/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-634333617/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5851173/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (491861787/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp111 rp112 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt163.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt163.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt163.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt163.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (38830617/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (316670391/2000000000) := imul_nn (38830617/250000000) (316670391/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1602578283/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1572421491/10000000000) := imul_px (-1602578283/10000000000) (-1572421491/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-69435719/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (314684721/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-728149479/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-135069963/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp113 rp114 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt164.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt164.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt164.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt164.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2100639089/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (132899653/625000000) := imul_nn (2100639089/10000000000) (132899653/625000000) hp15 hc15 (by norm_num)
  have hi15 : (358527859/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (95428021/2500000000) := imul_nn (358527859/10000000000) (95428021/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (203120337/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2441079169/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1097771099/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-34942381/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt165.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt165.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt165.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt165.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (483982049/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (995857329/10000000000) := imul_nn (483982049/5000000000) (995857329/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (112874133/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (229378433/1250000000) := imul_nn (112874133/625000000) (229378433/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (749791867/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1718468249/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (708215029/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (284044961/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp117 rp118 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt166.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt166.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt166.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt166.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-703606859/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-169578123/2500000000) := imul_px (-703606859/10000000000) (-169578123/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1861470477/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1888745731/10000000000) := imul_nn (1861470477/10000000000) (1888745731/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2295560609/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1379312003/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1284842753/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (120997023/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt167.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt167.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt167.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt167.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1781375863/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-175376909/1000000000) := imul_px (-1781375863/10000000000) (-175376909/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (773082659/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (49944879/625000000) := imul_nn (773082659/10000000000) (49944879/625000000) hp18 hs18 (by norm_num)
  have hS18 : (257092373/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (251213729/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (668553633/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3824043639/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp121 rp122 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt168.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt168.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt168.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt168.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1783145737/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1756563681/10000000000) := imul_px (-1783145737/10000000000) (-1756563681/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-63433257/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-609522977/10000000000) := imul_px (-63433257/1000000000) (-609522977/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1268960991/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-150341753/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (541687119/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1607260331/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp123 rp124 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt169.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt169.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt169.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt169.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-911627627/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-885217077/10000000000) := imul_px (-911627627/10000000000) (-885217077/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-399737829/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-24552763/156250000) := imul_px (-399737829/2500000000) (-24552763/156250000) hp20 hs20 (by norm_num)
  have hS20 : (-1090294309/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-818462921/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1109484279/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (164314383/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp125 rp126 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt170.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt170.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt170.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt170.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (283012149/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (30457039/1000000000) := imul_nn (283012149/10000000000) (30457039/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-351920833/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-433939609/2500000000) := imul_px (-351920833/2000000000) (-433939609/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1897576469/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-333088863/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-325059943/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-46307303/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp127 rp128 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt171.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt171.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt171.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt171.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (622539669/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (318171849/2500000000) := imul_nn (622539669/5000000000) (318171849/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-149317301/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1167055083/10000000000) := imul_px (-149317301/1250000000) (-1167055083/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-652497131/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-7458507/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-922329147/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1259669689/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp176 rp177 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt172.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt172.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt172.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt172.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1656905009/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (839839979/5000000000) := imul_nn (1656905009/10000000000) (839839979/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-46267463/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-105577721/5000000000) := imul_px (-46267463/2000000000) (-105577721/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (502203939/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (810005951/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2075995609/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1470825131/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-175606759/2500000000) (-43158151/1000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-7259142361/2500000000) (-10283656691/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (38108815207/10000000000) (19316319517/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8369818727/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (8816872071/5000000000) := iadd (8369818727/10000000000) (8816872071/5000000000) (iadd (-23233591/7812500) (-5249723723/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (175564477/125000000) (453176181/200000000) hT hS23 (by norm_num)
  have f2 := imul_nx (631995173/10000000000) (450069361/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1064151649/2000000000) (-2428287583/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (4500398651/2500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13673786061/5000000000) := isub (4500398651/2500000000) (13673786061/5000000000) (isub (6572509719/5000000000) (22026813877/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-182074683/2500000000) (-711951371/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3235672553/10000000000) (-2952696453/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-792794257/2000000000) (-229040489/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5792341293/2500000000) (11746687597/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (90730853/10000000000) (50153207/5000000000) hM hi23 (by norm_num)
  have hYI := isub (11534529379/5000000000) (23402644341/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979391585589/5000000000) (-1957822234779/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9285931587/5000000000) (4917240143/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-32901288347/1000000000) (-324392546753/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-455016453/10000000000) (-392154997/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-329467899923/10000000000) (-1299138807/40000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3077181311/10000000000) (3303755887/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (20670240967/5000000000) (45313963949/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-21118391319/5000000000) (-38036726047/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9008418363/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (921948681/500000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6147240611/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (15675228519/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9008418363/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6147240611/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (145/256) (73/128) (28645/2048) (2840725/16777216) (9008418363/10000000000) (6147240611/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp178 rp179 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3253309217/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6484799709/10000000000) := imul_px (-3253309217/5000000000) (-6484799709/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-876829477/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-866600803/5000000000) := imul_px (-876829477/5000000000) (-866600803/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1746690783/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3515200291/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-876829477/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-866600803/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-501551749/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-997418943/2000000000) := imul_px (-501551749/1000000000) (-997418943/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (918863861/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (116528063/625000000) := imul_nn (918863861/5000000000) (116528063/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-380533981/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-183986803/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2627149/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (65623701/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (389947463/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (786316487/2000000000) := imul_nn (389947463/1000000000) (786316487/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (562339153/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2280456973/10000000000) := imul_nn (562339153/2500000000) (2280456973/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1188669353/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2459688011/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (116671269/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3858727/16000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3508363923/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-695084049/2000000000) := imul_px (-3508363923/10000000000) (-695084049/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-120509839/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1896086507/10000000000) := imul_px (-120509839/625000000) (-1896086507/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1131025217/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-507866117/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (101316989/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (128904467/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp186 rp187 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1778948333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (179247723/500000000) := imul_nn (1778948333/5000000000) (179247723/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-342688483/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-63663307/2000000000) := imul_px (-342688483/10000000000) (-63663307/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2426871449/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1284611113/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (62579473/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (197301333/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp188 rp189 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-4889149/31250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1533501989/10000000000) := imul_px (-4889149/31250000) (-1533501989/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2879414003/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (4549587/15625000) := imul_nn (2879414003/10000000000) (4549587/15625000) hp7 hs7 (by norm_num)
  have hS7 : (862343769/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1035720237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (735498369/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3109037013/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-135318389/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-266507019/1250000000) := imul_px (-135318389/625000000) (-266507019/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2170396387/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2137353537/10000000000) := imul_px (-2170396387/10000000000) (-2137353537/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-260550091/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-219267183/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (771597089/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (242920869/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2142466669/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (543727963/2500000000) := imul_nn (2142466669/10000000000) (543727963/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1867645101/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-917766347/5000000000) := imul_px (-1867645101/10000000000) (-917766347/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (419858107/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1078575937/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-274012003/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-431924609/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (959442701/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (975490223/5000000000) := imul_nn (959442701/5000000000) (975490223/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (917410403/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (466706371/2500000000) := imul_nn (917410403/5000000000) (466706371/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (172412601/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3029556383/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (369386397/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (501488133/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp196 rp197 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-321112549/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1254651459/10000000000) := imul_px (-321112549/2500000000) (-1254651459/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (435851319/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (221018623/1000000000) := imul_nn (435851319/2000000000) (221018623/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (73707571/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (443726231/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2918029389/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3137854/9765625) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp198 rp199 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2390824829/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1182114739/5000000000) := imul_px (-2390824829/10000000000) (-1182114739/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-105039407/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-395836963/10000000000) := imul_px (-105039407/2500000000) (-395836963/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-916673409/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-294662277/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2497871761/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2817325533/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp200 rp201 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-654802489/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-628686773/10000000000) := imul_px (-654802489/10000000000) (-628686773/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-278384373/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-219917037/1000000000) := imul_px (-278384373/1250000000) (-219917037/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-785737949/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1218011327/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (270796777/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (618155163/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp202 rp203 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1495931467/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (763064301/5000000000) := imul_nn (1495931467/10000000000) (763064301/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-81300869/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-797847497/5000000000) := imul_px (-81300869/500000000) (-797847497/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-75544431/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (12324691/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1355220603/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-977539831/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (104389779/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (528228167/2500000000) := imul_nn (104389779/500000000) (528228167/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (149279681/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (160659449/5000000000) := imul_nn (149279681/5000000000) (160659449/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2012251149/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2421029943/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1056661241/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-656220933/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp206 rp207 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (503074433/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (258566137/2500000000) := imul_nn (503074433/5000000000) (258566137/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (879574199/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (447047433/2500000000) := imul_nn (879574199/5000000000) (447047433/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (603680003/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3455294491/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (702487157/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1131968799/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-644027757/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-77367827/1250000000) := imul_px (-644027757/10000000000) (-77367827/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (232417613/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (117886907/625000000) := imul_nn (232417613/1250000000) (117886907/625000000) hp17 hs17 (by norm_num)
  have hS17 : (1187186129/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4538163/16000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2561828061/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3018159311/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp210 rp211 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1738857947/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1711181993/10000000000) := imul_px (-1738857947/10000000000) (-1711181993/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (10165601/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (839656247/10000000000) := imul_nn (10165601/125000000) (839656247/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (635514311/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (562584941/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3375076141/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1928907779/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp212 rp213 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-222476533/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-7015717/40000000) := imul_px (-222476533/1250000000) (-7015717/40000000) hp19 hc19 (by norm_num)
  have hi19 : (-575228717/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-275686777/5000000000) := imul_px (-575228717/10000000000) (-275686777/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1144297953/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-78594921/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2734226/9765625) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (826610501/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-947466979/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-920999439/10000000000) := imul_px (-947466979/10000000000) (-920999439/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-776657157/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-381464399/2500000000) := imul_px (-776657157/5000000000) (-381464399/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-522941233/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1549758807/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (124653311/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (222573051/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (228318037/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (124599101/5000000000) := imul_nn (228318037/10000000000) (124599101/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-218308349/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-53853939/312500000) := imul_px (-218308349/1250000000) (-53853939/312500000) hp21 hs21 (by norm_num)
  have hS21 : (-372689379/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-260112121/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-249966841/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1431459/250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (6921929/125000000) (400349919/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-3493768717/5000000000) (50018501/625000000) hT hI21 (by norm_num)
  have e3 := icmul (4794678777/10000000000) (2616581121/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1639104337/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (427134881/625000000) := iadd (-1639104337/10000000000) (427134881/625000000) (iadd (-3216891557/5000000000) (800497927/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-26045264409/10000000000) (-2271694543/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-12301601/5000000000) (107407627/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-4584475329/1250000000) (-1130932719/312500000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1985953469/2000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (1852684949/1000000000) := isub (1985953469/2000000000) (1852684949/1000000000) (isub (-26260079663/10000000000) (-9074476571/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-107077353/10000000000) (-97213539/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-3051280231/1250000000) (-2408112541/1000000000) hT hi21 (by norm_num)
  have hY := iadd (-24517319201/10000000000) (-24178338949/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3190432413/10000000000) (696605101/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (366879959/5000000000) (15008699/200000000) hM hi21 (by norm_num)
  have hYI := isub (2439997463/10000000000) (2749265587/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956012708099/10000000000) (-488763105869/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (9825210571/5000000000) (5186750889/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-9748696999/2000000000) (-11159343289/2500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-144935811/400000000) (-169320413/500000000) hwi hi21 (by norm_num)
  have hZ := iadd (-5236688027/1000000000) (-6002972677/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (224327279/5000000000) (517011599/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (168459638329/5000000000) (341611123943/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-68232493877/2000000000) (-336402265059/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1280282507/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (590695223/312500000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1800328807/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (998245071/625000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1280282507/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1800328807/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (73/128) (147/256) (114499/8192) (369447/2097152) (1280282507/1250000000) (1800328807/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp178 rp179 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6502631647/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1296046897/2000000000) := imul_px (-6502631647/10000000000) (-1296046897/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-885272669/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-349604899/2000000000) := imul_px (-885272669/5000000000) (-349604899/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3497368353/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (703953103/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-885272669/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-349604899/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp180 rp181 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt64.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5021933221/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-998654811/2000000000) := imul_px (-5021933221/10000000000) (-998654811/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1820275629/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (923846183/5000000000) := imul_nn (1820275629/10000000000) (923846183/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-381141217/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-73675427/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (49730291/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (99667871/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3889602563/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3921472809/10000000000) := imul_nn (3889602563/10000000000) (3921472809/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2266745829/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (459487311/2000000000) := imul_nn (2266745829/10000000000) (459487311/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (473007539/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2447964269/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (57911903/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1198552213/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp184 rp185 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt66.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt66.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-349793573/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-216575497/625000000) := imul_px (-349793573/1000000000) (-216575497/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-389336199/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-383003337/2000000000) := imul_px (-389336199/2000000000) (-383003337/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-226579607/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1017243683/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2958361/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (482087741/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp186 rp187 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3559844429/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3586756641/10000000000) := imul_nn (3559844429/10000000000) (3586756641/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-80380391/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-297618663/10000000000) := imul_px (-80380391/2500000000) (-297618663/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1213473197/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1284756479/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (48273561/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (92234539/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp188 rp189 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt68.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt68.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt68.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt68.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-791361269/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-310400619/2000000000) := imul_px (-791361269/5000000000) (-310400619/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2869603607/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (725441269/2500000000) := imul_nn (2869603607/10000000000) (725441269/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (52763991/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1017509863/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (182367323/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1543117077/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp190 rp191 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt69.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt69.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt69.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt69.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-430055257/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2117327099/10000000000) := imul_px (-430055257/2000000000) (-2117327099/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-437000473/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1076010351/5000000000) := imul_px (-437000473/2000000000) (-1076010351/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1306052429/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-274954309/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (732874803/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (233553363/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt70.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt70.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt70.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt70.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (269477347/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1094283097/5000000000) := imul_nn (269477347/1250000000) (1094283097/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1851948861/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-181951031/1000000000) := imul_px (-1851948861/10000000000) (-181951031/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (849766347/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (544374479/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-559537029/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-442648429/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp194 rp195 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt71.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt71.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt71.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt71.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1904570553/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1936258471/10000000000) := imul_nn (1904570553/10000000000) (1936258471/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1850073223/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (188169103/1000000000) := imul_nn (1850073223/10000000000) (188169103/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (27543369/100000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3025007429/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (146199833/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (249098543/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp196 rp197 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt72.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt72.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt72.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt72.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-650897757/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-635760723/5000000000) := imul_px (-650897757/5000000000) (-635760723/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (27114153/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (220034169/1000000000) := imul_nn (27114153/125000000) (220034169/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (726270693/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1753485983/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (580026281/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1598367931/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp198 rp199 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1193818087/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-94435983/400000000) := imul_px (-1193818087/5000000000) (-94435983/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-219417097/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-414284059/10000000000) := imul_px (-219417097/5000000000) (-414284059/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-233773697/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-75926699/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2461297211/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2782451803/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp200 rp201 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt74.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt74.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt74.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt74.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-635998963/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-305351343/5000000000) := imul_px (-635998963/10000000000) (-305351343/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-69755413/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1102286187/5000000000) := imul_px (-69755413/312500000) (-1102286187/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1571093751/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-609058139/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (45824799/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (577879429/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp202 rp203 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (754586463/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (24055073/156250000) := imul_nn (754586463/5000000000) (24055073/156250000) hp14 hc14 (by norm_num)
  have hi14 : (-40336953/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1583039687/10000000000) := imul_px (-40336953/250000000) (-1583039687/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2476833/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (160704197/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-11074833/80000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-502580129/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt76.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt76.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt76.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt76.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1042375201/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (263753517/1250000000) := imul_nn (1042375201/5000000000) (263753517/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (317906113/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (340916399/10000000000) := imul_nn (317906113/10000000000) (340916399/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2022829577/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (243143653/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-266612003/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-664243859/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp206 rp207 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt77.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt77.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt77.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt77.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (990768327/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (509194079/5000000000) := imul_nn (990768327/10000000000) (509194079/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1768188779/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1796943523/10000000000) := imul_nn (1768188779/10000000000) (1796943523/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (188349869/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (215614043/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (701740767/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (70793729/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp208 rp209 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt78.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt78.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt78.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt78.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-661328953/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-19885421/312500000) := imul_px (-661328953/10000000000) (-19885421/312500000) hp17 hc17 (by norm_num)
  have hi17 : (463347811/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (376052821/2000000000) := imul_nn (463347811/2500000000) (376052821/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2352268951/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (175843201/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2555132011/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3012963769/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp210 rp211 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt79.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt79.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt79.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt79.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-349265459/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1718896653/10000000000) := imul_px (-349265459/2000000000) (-1718896653/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (49840341/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (164676039/2000000000) := imul_nn (49840341/625000000) (164676039/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (75742707/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1094594563/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3352577467/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (959085991/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp212 rp213 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt80.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt80.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt80.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt80.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-354850109/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-437080679/2500000000) := imul_px (-354850109/2000000000) (-437080679/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-592436383/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-284309647/5000000000) := imul_px (-592436383/10000000000) (-284309647/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1168308889/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-653728153/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (690035271/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (326772467/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp214 rp215 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt81.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt81.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt81.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt81.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-466256669/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-452898477/5000000000) := imul_px (-466256669/5000000000) (-452898477/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-781219933/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1534830211/10000000000) := imul_px (-781219933/5000000000) (-1534830211/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2100822227/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1559525107/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (598850609/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1732894459/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp216 rp217 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt82.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt82.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt82.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt82.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (245300041/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (266075733/10000000000) := imul_nn (245300041/10000000000) (266075733/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-872053163/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-860430231/5000000000) := imul_px (-872053163/5000000000) (-860430231/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-927761093/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-646724687/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-136601277/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (12033997/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp218 rp219 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt83.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt83.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt83.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt83.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1206124277/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (154132139/1250000000) := imul_nn (1206124277/10000000000) (154132139/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-602661747/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-294610563/2500000000) := imul_px (-602661747/5000000000) (-294610563/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-649397909/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-30196131/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-875864301/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-233281651/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (6428473/2500000000) (55807633/2000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-24489559311/10000000000) (-16302805027/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (13267367047/5000000000) (1695453529/625000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (82835547/400000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (5551744801/5000000000) := iadd (82835547/400000000) (5551744801/5000000000) (iadd (-24463845419/10000000000) (-8011883431/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9078728629/10000000000) (-42204917/500000000) hT hS22 (by norm_num)
  have f2 := imul_nx (124158691/2500000000) (188173971/2500000000) hM hI22 (by norm_num)
  have f3 := icmul (-6629279217/2500000000) (-3240716193/1250000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (16094305031/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (6294095941/2500000000) := isub (16094305031/10000000000) (6294095941/2500000000) (isub (-9831424513/10000000000) (-83795819/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-132457307/2500000000) (-256772551/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-8425346587/5000000000) (-8235501673/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-8690261201/5000000000) (-530767139/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (4214478259/2500000000) (8619207691/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (100351723/2000000000) (517912439/10000000000) hM hi22 (by norm_num)
  have hYI := isub (16340000597/10000000000) (16736656767/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978467073739/5000000000) (-1955973645597/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19655055999/10000000000) (4150379181/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-241301156827/10000000000) (-29489341239/1250000000) hw hr22 (by norm_num)
  have g2 := imul_px (-156329673/625000000) (-463246969/2000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-48760486319/2000000000) (-238230964757/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (118532201/500000000) (639706821/2500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (28812524847/1250000000) (235873870417/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-233503226397/10000000000) (-56985342873/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9639668839/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (3778272157/2000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (855186841/1250000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16142969181/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9639668839/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (855186841/1250000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (73/128) (147/256) (57263/4096) (2878193/16777216) (9639668839/10000000000) (855186841/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

end RB2_H_c81
end EM

#print axioms EM.RB2_H_c81.tile0
#print axioms EM.RB2_H_c81.tile1
#print axioms EM.RB2_H_c81.tile2
#print axioms EM.RB2_H_c81.tile3
#print axioms EM.RB2_H_c81.tile4
#print axioms EM.RB2_H_c81.tile5
#print axioms EM.RB2_H_c81.tile6
#print axioms EM.RB2_H_c81.tile7
#print axioms EM.RB2_H_c81.tile8
#print axioms EM.RB2_H_c81.tile9
