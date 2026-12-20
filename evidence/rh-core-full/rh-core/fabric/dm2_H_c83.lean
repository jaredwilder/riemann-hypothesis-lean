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
namespace RB2_H_c83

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

theorem pt0 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (145/256) 145 256 (11329599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 144 256 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2362665793/2500000000) ≤ Real.cos (719/256) ∧ Real.cos (719/256) ≤ (-9450663171/10000000000)) ∧ ((3268786567/10000000000) ≤ Real.sin (719/256) ∧ Real.sin (719/256) ≤ (408598321/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (145/256) 145 256 (4502413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 144 256 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((266126381/312500000) ≤ Real.cos (565/1024) ∧ Real.cos (565/1024) ≤ (8516044193/10000000000)) ∧ ((1310462497/2500000000) ≤ Real.sin (565/1024) ∧ Real.sin (565/1024) ≤ (5241849989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (145/256) 145 256 (3825421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 144 256 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8611788323/10000000000) ≤ Real.cos (3763/1024) ∧ Real.cos (3763/1024) ≤ (-4305894161/5000000000)) ∧ ((-2541510471/5000000000) ≤ Real.sin (3763/1024) ∧ Real.sin (3763/1024) ≤ (-5083020941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (145/256) 145 256 (3371233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 144 256 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (145/256) 145 256 (3040465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 144 256 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (145/256) 145 256 (2786255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 144 256 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (145/256) 145 256 (1291647/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 144 256 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7866022753/10000000000) ≤ Real.cos (11505/2048) ∧ Real.cos (11505/2048) ≤ (3933011377/5000000000)) ∧ ((-771825009/1250000000) ≤ Real.sin (11505/2048) ∧ Real.sin (11505/2048) ≤ (-6174600071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (145/256) 145 256 (4833155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 144 256 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (145/256) 145 256 (4553165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 144 256 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-541131289/1000000000) ≤ Real.cos (1097/512) ∧ Real.cos (1097/512) ≤ (-5411312889/10000000000)) ∧ ((4204690619/5000000000) ≤ Real.sin (1097/512) ∧ Real.sin (1097/512) ≤ (8409381239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (145/256) 145 256 (4313883/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 144 256 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4880837703/5000000000) ≤ Real.cos (3441/1024) ∧ Real.cos (3441/1024) ≤ (-1952335081/2000000000)) ∧ ((-2170182777/10000000000) ≤ Real.sin (3441/1024) ∧ Real.sin (3441/1024) ≤ (-271272847/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (145/256) 145 256 (64163/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 144 256 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (145/256) 145 256 (3924417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 144 256 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((721300009/1000000000) ≤ Real.cos (11301/2048) ∧ Real.cos (11301/2048) ≤ (7213000091/10000000000)) ∧ ((-1731556917/2500000000) ≤ Real.sin (11301/2048) ∧ Real.sin (11301/2048) ≤ (-6926227667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (145/256) 145 256 (1881549/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 144 256 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1960055513/2000000000) ≤ Real.cos (205/1024) ∧ Real.cos (205/1024) ≤ (4900138783/5000000000)) ∧ ((994303731/5000000000) ≤ Real.sin (205/1024) ∧ Real.sin (205/1024) ≤ (1988607463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (145/256) 145 256 (56545/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 144 256 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2252300869/5000000000) ≤ Real.cos (565/512) ∧ Real.cos (565/512) ≤ (4504601739/10000000000)) ∧ ((8927965231/10000000000) ≤ Real.sin (565/512) ∧ Real.sin (565/512) ≤ (557997827/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (145/256) 145 256 (872245/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 144 256 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (145/256) 145 256 (3371209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 144 256 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9250460469/10000000000) ≤ Real.cos (1409/512) ∧ Real.cos (1409/512) ≤ (-2312615117/2500000000)) ∧ ((3798549871/10000000000) ≤ Real.sin (1409/512) ∧ Real.sin (1409/512) ≤ (237409367/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (145/256) 145 256 (1631907/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 144 256 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (145/256) 145 256 (1582689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 144 256 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4669393667/10000000000) ≤ Real.cos (541/128) ∧ Real.cos (541/128) ≤ (-2334696833/5000000000)) ∧ ((-176857867/200000000) ≤ Real.sin (541/128) ∧ Real.sin (541/128) ≤ (-8842893349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (145/256) 145 256 (3074737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 144 256 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1955229923/10000000000) ≤ Real.cos (5027/1024) ∧ Real.cos (5027/1024) ≤ (488807481/2500000000)) ∧ ((-9806991177/10000000000) ≤ Real.sin (5027/1024) ∧ Real.sin (5027/1024) ≤ (-1225873897/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (145/256) 145 256 (1495465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 144 256 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3748701753/5000000000) ≤ Real.cos (11387/2048) ∧ Real.cos (11387/2048) ≤ (7497403507/10000000000)) ∧ ((-6617321261/10000000000) ≤ Real.sin (11387/2048) ∧ Real.sin (11387/2048) ≤ (-330866063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (145/256) 145 256 (2913151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 144 256 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (145/256) 145 256 (177545/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 144 256 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (145/256) 145 256 (693265/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 144 256 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((1209252447/2500000000) ≤ Real.cos (2183/2048) ∧ Real.cos (2183/2048) ≤ (4837009789/10000000000)) ∧ ((1094041649/1250000000) ≤ Real.sin (2183/2048) ∧ Real.sin (2183/2048) ≤ (8752333193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (145/256) 145 256 (2709677/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (85749/524288) :=
  rpow_hi 25 (by norm_num) (9/16) 144 256 (85749/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1325073/8388608) ≤ (((26:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (145/256) 145 256 (1325073/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1342047/8388608) :=
  rpow_hi 26 (by norm_num) (9/16) 144 256 (1342047/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-1353854597/2500000000) ≤ Real.cos (4389/2048) ∧ Real.cos (4389/2048) ≤ (-5415418387/10000000000)) ∧ ((8406737993/10000000000) ≤ Real.sin (4389/2048) ∧ Real.sin (4389/2048) ≤ (4203368997/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (162131/1048576) ≤ (((27:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (145/256) 145 256 (162131/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2627715/16777216) :=
  rpow_hi 27 (by norm_num) (9/16) 144 256 (2627715/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9615158259/10000000000) ≤ Real.cos (1751/512) ∧ Real.cos (1751/512) ≤ (-4807579129/5000000000)) ∧ ((-343436941/1250000000) ≤ Real.sin (1751/512) ∧ Real.sin (1751/512) ≤ (-2747495527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((4246463281/5000000000) ≤ Real.cos (1139/2048) ∧ Real.cos (1139/2048) ≤ (8492926563/10000000000)) ∧ ((211168931/400000000) ≤ Real.sin (1139/2048) ∧ Real.sin (1139/2048) ≤ (1319805819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-8586866323/10000000000) ≤ Real.cos (471/128) ∧ Real.cos (471/128) ≤ (-4293433161/5000000000)) ∧ ((-5125009929/10000000000) ≤ Real.sin (471/128) ∧ Real.sin (471/128) ≤ (-640626241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9986869183/10000000000) ≤ Real.cos (12763/2048) ∧ Real.cos (12763/2048) ≤ (156044831/156250000)) ∧ ((-51229279/1000000000) ≤ Real.sin (12763/2048) ∧ Real.sin (12763/2048) ≤ (-512292789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((247219859/312500000) ≤ Real.cos (45/8) ∧ Real.cos (45/8) ≤ (7911035489/10000000000)) ∧ ((-2446729/4000000) ≤ Real.sin (45/8) ∧ Real.sin (45/8) ≤ (-6116822499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((1369688703/2000000000) ≤ Real.cos (209/256) ∧ Real.cos (209/256) ≤ (1712110879/2500000000)) ∧ ((7286893811/10000000000) ≤ Real.sin (209/256) ∧ Real.sin (209/256) ≤ (1821723453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-342558131/625000000) ≤ Real.cos (4405/2048) ∧ Real.cos (4405/2048) ≤ (-1096186019/2000000000)) ∧ ((1672834783/2000000000) ≤ Real.sin (4405/2048) ∧ Real.sin (4405/2048) ≤ (2091043479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-4871662549/5000000000) ≤ Real.cos (6899/2048) ∧ Real.cos (6899/2048) ≤ (-9743325097/10000000000)) ∧ ((-2251136613/10000000000) ≤ Real.sin (6899/2048) ∧ Real.sin (6899/2048) ≤ (-562784153/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-2212842471/10000000000) ≤ Real.cos (4597/1024) ∧ Real.cos (4597/1024) ≤ (-221284247/1000000000)) ∧ ((-975209353/1000000000) ≤ Real.sin (4597/1024) ∧ Real.sin (4597/1024) ≤ (-9752093529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((9782421273/10000000000) ≤ Real.cos (107/512) ∧ Real.cos (107/512) ≤ (4891210637/5000000000)) ∧ ((1037332399/5000000000) ≤ Real.sin (107/512) ∧ Real.sin (107/512) ≤ (2074664799/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((552697659/1250000000) ≤ Real.cos (2279/2048) ∧ Real.cos (2279/2048) ≤ (4421581273/10000000000)) ∧ ((4484685581/5000000000) ≤ Real.sin (2279/2048) ∧ Real.sin (2279/2048) ≤ (8969371163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-3807705279/10000000000) ≤ Real.cos (4017/2048) ∧ Real.cos (4017/2048) ≤ (-1903852639/5000000000)) ∧ ((9246695653/10000000000) ≤ Real.sin (4017/2048) ∧ Real.sin (4017/2048) ≤ (4623347827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-9285302329/10000000000) ≤ Real.cos (5655/2048) ∧ Real.cos (5655/2048) ≤ (-1160662791/1250000000)) ∧ ((3712567933/10000000000) ≤ Real.sin (5655/2048) ∧ Real.sin (5655/2048) ≤ (1856283967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-4582816007/10000000000) ≤ Real.cos (2169/512) ∧ Real.cos (2169/512) ≤ (-2291408003/5000000000)) ∧ ((-4444035257/5000000000) ≤ Real.sin (2169/512) ∧ Real.sin (2169/512) ≤ (-8888070513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((256363321/1250000000) ≤ Real.cos (5037/1024) ∧ Real.cos (5037/1024) ≤ (2050906569/10000000000)) ∧ ((-9787429809/10000000000) ≤ Real.sin (5037/1024) ∧ Real.sin (5037/1024) ≤ (-611714363/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1891215391/2500000000) ≤ Real.cos (713/128) ∧ Real.cos (713/128) ≤ (1512972313/2000000000)) ∧ ((-6540097057/10000000000) ≤ Real.sin (713/128) ∧ Real.sin (713/128) ≤ (-204378033/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((2489811107/2500000000) ≤ Real.cos (12683/2048) ∧ Real.cos (12683/2048) ≤ (9959244429/10000000000)) ∧ ((-180382973/2000000000) ≤ Real.sin (12683/2048) ∧ Real.sin (12683/2048) ≤ (-56369679/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((4374974381/5000000000) ≤ Real.cos (1035/2048) ∧ Real.cos (1035/2048) ≤ (8749948763/10000000000)) ∧ ((4841321787/10000000000) ≤ Real.sin (1035/2048) ∧ Real.sin (1035/2048) ≤ (1210330447/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((148209791/312500000) ≤ Real.cos (2205/2048) ∧ Real.cos (2205/2048) ≤ (4742713313/10000000000)) ∧ ((4401893639/5000000000) ≤ Real.sin (2205/2048) ∧ Real.sin (2205/2048) ≤ (8803787279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-546646927/10000000000) ≤ Real.cos (3329/2048) ∧ Real.cos (3329/2048) ≤ (-273323463/5000000000)) ∧ ((4992523839/5000000000) ≤ Real.sin (3329/2048) ∧ Real.sin (3329/2048) ≤ (9985047679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-1101082191/2000000000) ≤ Real.cos (4411/2048) ∧ Real.cos (4411/2048) ≤ (-2752705477/5000000000)) ∧ ((834808063/1000000000) ≤ Real.sin (4411/2048) ∧ Real.sin (4411/2048) ≤ (8348080631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-887683501/1000000000) ≤ Real.cos (2727/1024) ∧ Real.cos (2727/1024) ≤ (-8876835009/10000000000)) ∧ ((4604541259/10000000000) ≤ Real.sin (2727/1024) ∧ Real.sin (2727/1024) ≤ (230227063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (2541207/16777216) ≤ (((28:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (145/256) 145 256 (2541207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((28:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1287253/8388608) :=
  rpow_hi 28 (by norm_num) (9/16) 144 256 (1287253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (2491197/16777216) ≤ (((29:ℕ)):ℝ)^(-((145/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (145/256) 145 256 (2491197/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((29:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2524187/16777216) :=
  rpow_hi 29 (by norm_num) (9/16) 144 256 (2524187/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 146 256 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((2:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2832401/4194304) :=
  rpow_hi 2 (by norm_num) (145/256) 145 256 (2832401/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 146 256 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((3:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (9004831/16777216) :=
  rpow_hi 3 (by norm_num) (145/256) 145 256 (9004831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 146 256 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((4:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (7650847/16777216) :=
  rpow_hi 4 (by norm_num) (145/256) 145 256 (7650847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 146 256 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((5:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6742471/16777216) :=
  rpow_hi 5 (by norm_num) (145/256) 145 256 (6742471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 146 256 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((6:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (6080935/16777216) :=
  rpow_hi 6 (by norm_num) (145/256) 145 256 (6080935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 146 256 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((7:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5572515/16777216) :=
  rpow_hi 7 (by norm_num) (145/256) 145 256 (5572515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 146 256 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((8:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (5166593/16777216) :=
  rpow_hi 8 (by norm_num) (145/256) 145 256 (5166593/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 146 256 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((9:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (604145/2097152) :=
  rpow_hi 9 (by norm_num) (145/256) 145 256 (604145/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 146 256 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((10:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2276585/8388608) :=
  rpow_hi 10 (by norm_num) (145/256) 145 256 (2276585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 146 256 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((11:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (134809/524288) :=
  rpow_hi 11 (by norm_num) (145/256) 145 256 (134809/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 146 256 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((12:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (4106437/16777216) :=
  rpow_hi 12 (by norm_num) (145/256) 145 256 (4106437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 146 256 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((13:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1962211/8388608) :=
  rpow_hi 13 (by norm_num) (145/256) 145 256 (1962211/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 146 256 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((14:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3763103/16777216) :=
  rpow_hi 14 (by norm_num) (145/256) 145 256 (3763103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 146 256 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((15:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3618885/16777216) :=
  rpow_hi 15 (by norm_num) (145/256) 145 256 (3618885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 146 256 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((16:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3488985/16777216) :=
  rpow_hi 16 (by norm_num) (145/256) 145 256 (3488985/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 146 256 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((17:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1685607/8388608) :=
  rpow_hi 17 (by norm_num) (145/256) 145 256 (1685607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 146 256 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((18:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3263819/16777216) :=
  rpow_hi 18 (by norm_num) (145/256) 145 256 (3263819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 146 256 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((19:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (3165383/16777216) :=
  rpow_hi 19 (by norm_num) (145/256) 145 256 (3165383/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 146 256 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((20:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1537371/8388608) :=
  rpow_hi 20 (by norm_num) (145/256) 145 256 (1537371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 146 256 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((21:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2990935/16777216) :=
  rpow_hi 21 (by norm_num) (145/256) 145 256 (2990935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (73/128) 146 256 (719547/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((22:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (728289/4194304) :=
  rpow_hi 22 (by norm_num) (145/256) 145 256 (728289/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (73/128) 146 256 (2806139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((23:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2840725/16777216) :=
  rpow_hi 23 (by norm_num) (145/256) 145 256 (2840725/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (73/128) 146 256 (2738847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((24:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2773065/16777216) :=
  rpow_hi 24 (by norm_num) (145/256) 145 256 (2773065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (73/128) 146 256 (668955/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((25:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (1354841/8388608) :=
  rpow_hi 25 (by norm_num) (145/256) 145 256 (1354841/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (73/128) 146 256 (2616631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((26:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2650151/16777216) :=
  rpow_hi 26 (by norm_num) (145/256) 145 256 (2650151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (73/128) 146 256 (2560913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((27:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (2594101/16777216) :=
  rpow_hi 27 (by norm_num) (145/256) 145 256 (2594101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (73/128) 146 256 (313543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((28:ℕ)):ℝ)^(-((145/256):ℝ)) ≤ (635303/4194304) :=
  rpow_hi 28 (by norm_num) (145/256) 145 256 (635303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (147/256) 147 256 (2817103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 146 256 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (147/256) 147 256 (8927869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 146 256 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (147/256) 147 256 (7568427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 146 256 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (147/256) 147 256 (6658219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 146 256 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (147/256) 147 256 (5996401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 146 256 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (147/256) 147 256 (5488435/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 146 256 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (147/256) 147 256 (1270833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 146 256 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (147/256) 147 256 (2375449/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 146 256 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (147/256) 147 256 (4471991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 146 256 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (147/256) 147 256 (1058455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 146 256 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (147/256) 147 256 (4027481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 146 256 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (147/256) 147 256 (3846559/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 146 256 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (147/256) 147 256 (1843153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 146 256 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (147/256) 147 256 (3543121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 146 256 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (147/256) 147 256 (1707109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 146 256 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (147/256) 147 256 (25761/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 146 256 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (147/256) 147 256 (3190939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 146 256 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (147/256) 147 256 (1546697/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 146 256 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (147/256) 147 256 (3003611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 146 256 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (147/256) 147 256 (2920629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 146 256 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (147/256) 147 256 (710911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 146 256 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((9926201659/10000000000) ≤ Real.cos (12619/2048) ∧ Real.cos (12619/2048) ≤ (496310083/500000000)) ∧ ((-1212650249/10000000000) ≤ Real.sin (12619/2048) ∧ Real.sin (12619/2048) ≤ (-151581281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (147/256) 147 256 (1385989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((23:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (21923/131072) :=
  rpow_hi 23 (by norm_num) (73/128) 146 256 (21923/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((1769932313/2000000000) ≤ Real.cos (31/64) ∧ Real.cos (31/64) ≤ (4424830783/5000000000)) ∧ ((931310693/2000000000) ≤ Real.sin (31/64) ∧ Real.sin (31/64) ≤ (2328276733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp253 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (147/256) 147 256 (84533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((24:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (684713/4194304) :=
  rpow_hi 24 (by norm_num) (73/128) 146 256 (684713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 148 256 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((2:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (11268417/16777216) :=
  rpow_hi 2 (by norm_num) (147/256) 147 256 (11268417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 148 256 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((3:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4463937/8388608) :=
  rpow_hi 3 (by norm_num) (147/256) 147 256 (4463937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 148 256 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((4:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (473027/1048576) :=
  rpow_hi 4 (by norm_num) (147/256) 147 256 (473027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 148 256 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((5:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (416139/1048576) :=
  rpow_hi 5 (by norm_num) (147/256) 147 256 (416139/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 148 256 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((6:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2998203/8388608) :=
  rpow_hi 6 (by norm_num) (147/256) 147 256 (2998203/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 148 256 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((7:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (686055/2097152) :=
  rpow_hi 7 (by norm_num) (147/256) 147 256 (686055/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 148 256 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((8:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (5083337/16777216) :=
  rpow_hi 8 (by norm_num) (147/256) 147 256 (5083337/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 148 256 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((9:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4750903/16777216) :=
  rpow_hi 9 (by norm_num) (147/256) 147 256 (4750903/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 148 256 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((10:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1117999/4194304) :=
  rpow_hi 10 (by norm_num) (147/256) 147 256 (1117999/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 148 256 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((11:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (4233825/16777216) :=
  rpow_hi 11 (by norm_num) (147/256) 147 256 (4233825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 148 256 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((12:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2013743/8388608) :=
  rpow_hi 12 (by norm_num) (147/256) 147 256 (2013743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 148 256 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((13:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (961641/4194304) :=
  rpow_hi 13 (by norm_num) (147/256) 147 256 (961641/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 148 256 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((14:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3686311/16777216) :=
  rpow_hi 14 (by norm_num) (147/256) 147 256 (3686311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 148 256 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((15:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1771563/8388608) :=
  rpow_hi 15 (by norm_num) (147/256) 147 256 (1771563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 148 256 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((16:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3414223/16777216) :=
  rpow_hi 16 (by norm_num) (147/256) 147 256 (3414223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 148 256 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((17:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3297413/16777216) :=
  rpow_hi 17 (by norm_num) (147/256) 147 256 (3297413/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 148 256 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((18:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (99717/524288) :=
  rpow_hi 18 (by norm_num) (147/256) 147 256 (99717/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 148 256 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((19:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (3093399/16777216) :=
  rpow_hi 19 (by norm_num) (147/256) 147 256 (3093399/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 148 256 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((20:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (93863/524288) :=
  rpow_hi 20 (by norm_num) (147/256) 147 256 (93863/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 148 256 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((21:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (1460317/8388608) :=
  rpow_hi 21 (by norm_num) (147/256) 147 256 (1460317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 148 256 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((22:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2843649/16777216) :=
  rpow_hi 22 (by norm_num) (147/256) 147 256 (2843649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 148 256 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((23:ℕ)):ℝ)^(-((147/256):ℝ)) ≤ (2771983/16777216) :=
  rpow_hi 23 (by norm_num) (147/256) 147 256 (2771983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (147/256) 147 256 (2642385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((25:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2675825/16777216) :=
  rpow_hi 25 (by norm_num) (73/128) 146 256 (2675825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (645885/4194304) ≤ (((26:ℕ)):ℝ)^(-((147/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (147/256) 147 256 (645885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((26:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (654159/4194304) :=
  rpow_hi 26 (by norm_num) (73/128) 146 256 (654159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1303476683/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6495427693/10000000000) := imul_px (-1303476683/2000000000) (-6495427693/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1852166213/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-228984411/1250000000) := imul_px (-1852166213/10000000000) (-228984411/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (696523317/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3504572307/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1852166213/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-228984411/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-637221763/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5068947323/10000000000) := imul_px (-637221763/1250000000) (-5068947323/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (109022173/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1772139591/10000000000) := imul_nn (109022173/625000000) (1772139591/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1615157519/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-195546877/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-21562289/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-59735697/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3877946227/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (977558361/2500000000) := imul_nn (3877946227/10000000000) (977558361/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1190674563/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1206255803/5000000000) := imul_nn (1190674563/5000000000) (1206255803/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (565697177/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (586464607/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2273537681/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2352775909/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3488596523/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-138204231/400000000) := imul_px (-3488596523/10000000000) (-138204231/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-2065558389/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81317283/400000000) := imul_px (-2065558389/10000000000) (-81317283/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-245161563/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1109247347/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (51994823/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (159921917/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1808974149/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (911168021/2500000000) := imul_nn (1808974149/5000000000) (911168021/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-219642247/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-97832013/5000000000) := imul_px (-219642247/10000000000) (-97832013/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2392140483/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2535424737/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2332591/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3880619/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-85059263/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-52147353/312500000) := imul_px (-85059263/500000000) (-52147353/312500000) hp7 hc7 (by norm_num)
  have hi7 : (71509903/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1446896673/5000000000) := imul_nn (71509903/250000000) (1446896673/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (690955223/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (866709441/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (569746633/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1508986577/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-421731883/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-41513469/200000000) := imul_px (-421731883/2000000000) (-41513469/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-7167021/31250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1130127609/5000000000) := imul_px (-7167021/31250000) (-1130127609/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-5537907/39062500) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1208964009/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (111057289/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (47357371/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2259328841/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1146155913/5000000000) := imul_nn (2259328841/10000000000) (1146155913/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1802696311/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1770237991/10000000000) := imul_px (-1802696311/10000000000) (-1770237991/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (841624649/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1083347817/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-623704933/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-202504011/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1865161801/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (474470743/2500000000) := imul_nn (1865161801/10000000000) (474470743/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (391283107/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (248653547/1250000000) := imul_nn (391283107/2000000000) (248653547/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (54135729/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2981230789/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (709005669/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (976708321/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1413514221/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1382448073/10000000000) := imul_px (-1413514221/10000000000) (-1382448073/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2156513443/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (547109807/2500000000) := imul_nn (2156513443/10000000000) (547109807/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1293272229/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (399695679/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (358189889/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3165147549/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2414869377/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-477404347/2000000000) := imul_px (-2414869377/10000000000) (-477404347/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-273286021/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-521061979/10000000000) := imul_px (-273286021/5000000000) (-521061979/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-280399287/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-788239019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (231894707/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (264408557/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-110657427/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-527509311/10000000000) := imul_px (-110657427/2000000000) (-527509311/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2301851597/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2274094317/10000000000) := imul_px (-2301851597/10000000000) (-2274094317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1674884283/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-131574833/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17095473/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (369991253/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1610714511/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1641833833/10000000000) := imul_nn (1610714511/10000000000) (1641833833/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-394285753/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1546097431/10000000000) := imul_px (-394285753/2500000000) (-1546097431/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-16042443/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (326085503/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1560047539/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-588053089/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2111997811/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (534591277/2500000000) := imul_nn (2111997811/10000000000) (534591277/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (419475233/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (221538413/5000000000) := imul_nn (419475233/10000000000) (221538413/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2047828039/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2464450611/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-570286153/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-91628669/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (928100377/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (238933683/2500000000) := imul_nn (928100377/10000000000) (238933683/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (926131451/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (376258777/2000000000) := imul_nn (926131451/5000000000) (376258777/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (92997763/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3420185343/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (177922649/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1148264533/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-382232581/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-147563457/2000000000) := imul_px (-382232581/5000000000) (-147563457/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1861740701/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (188986301/1000000000) := imul_nn (1861740701/10000000000) (188986301/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (1105731627/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1341184029/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2573431297/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3038127543/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1823682027/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1795914401/10000000000) := imul_px (-1823682027/10000000000) (-1795914401/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (730104693/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (756306773/10000000000) := imul_nn (730104693/10000000000) (756306773/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (387781227/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (886453657/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (330353599/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (948608579/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-446273497/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-87891997/500000000) := imul_px (-446273497/2500000000) (-87891997/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-43329453/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-667589447/10000000000) := imul_px (-43329453/625000000) (-667589447/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1397312761/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-871386283/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1305132371/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3126844869/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-874312683/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-847355669/10000000000) := imul_px (-874312683/10000000000) (-847355669/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-20552303/125000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-101010927/625000000) := imul_px (-20552303/125000000) (-101010927/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-567906361/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-26855343/156250000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (483040251/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1510670037/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (33973069/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (361671943/10000000000) := imul_nn (33973069/1000000000) (361671943/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-885513013/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-873271047/5000000000) := imul_px (-885513013/5000000000) (-873271047/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-965947377/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1357070009/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-201236381/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-235872057/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (647892753/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (33093601/250000000) := imul_nn (647892753/5000000000) (33093601/250000000) hp22 hc22 (by norm_num)
  have hi22 : (-36558859/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-571085537/5000000000) := imul_px (-36558859/312500000) (-571085537/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-9939207/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-33325969/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-493707253/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1378043131/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1683624253/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (853125199/5000000000) := imul_nn (1683624253/10000000000) (853125199/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-91024993/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-32359891/2000000000) := imul_px (-91024993/5000000000) (-32359891/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (209503001/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1672924429/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1078439499/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-769921293/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (725269459/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1477202563/10000000000) := imul_nn (725269459/5000000000) (1477202563/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (388407247/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (32093133/400000000) := imul_nn (388407247/5000000000) (32093133/400000000) hp24 hs24 (by norm_num)
  have hS24 : (2498053923/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (196882937/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-172508063/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-737514261/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (154702061/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (798906399/10000000000) := imul_nn (154702061/2000000000) (798906399/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (35232673/250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1435781909/10000000000) := imul_nn (35232673/250000000) (1435781909/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (817891057/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3949033391/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1827651/625000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (681902/9765625) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1325073/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1342047/8388608) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-79208599/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-15148609/2500000000) := imul_px (-79208599/10000000000) (-15148609/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1577672959/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1598692043/10000000000) := imul_nn (1577672959/10000000000) (1598692043/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3192355629/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (777687791/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (12855323/80000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2296959691/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (162131/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-855426217/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-207542819/2500000000) := imul_px (-855426217/10000000000) (-207542819/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (647613203/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (330340493/2500000000) := imul_nn (647613203/5000000000) (330340493/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (584232353/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3058267679/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2902141781/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3618321663/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-133799211/1000000000) (-1013277987/10000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (10152713651/2500000000) (25322288831/5000000000) hT hI27 (by norm_num)
  have e3 := icmul (-23096507859/10000000000) (-5603656113/2500000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (3235270927/2000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (27216675223/10000000000) := iadd (3235270927/2000000000) (27216675223/10000000000) (iadd (19636431247/5000000000) (1985251987/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8175401801/2500000000) (42805667767/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-98938483/625000000) (-1258350537/10000000000) hM hI27 (by norm_num)
  have f3 := icmul (17485556481/5000000000) (8919193311/2500000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-1716815503/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (9417570533/10000000000) := isub (-1716815503/10000000000) (9417570533/10000000000) (isub (33959957741/10000000000) (8877736699/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (89989269/2500000000) (37424897/1000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (9062315907/5000000000) (9247356267/5000000000) hT hi27 (by norm_num)
  have hY := iadd (1848458889/1000000000) (589655047/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-11973147641/10000000000) (-11616925543/10000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-578095863/10000000000) (-280801037/5000000000) hM hi27 (by norm_num)
  have hYI := isub (-11411545567/10000000000) (-137985371/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961555284411/10000000000) (-392118739247/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17491760253/10000000000) (3717874527/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (40690714263/2500000000) (167796581639/10000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (70799343/312500000) (2456329009/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (41257109007/2500000000) (21281613831/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1590183671/10000000000) (-363028923/2500000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-6479811397/250000000) (-6348531817/250000000) hw hi27 (by norm_num)
  have hZI := isub (252351089009/10000000000) (64435085047/2500000000) g3 g4 (by norm_num)
  have hPR2 : (7251220907/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (739994109/400000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2290730361/5000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (3183767639/2000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7251220907/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2290730361/5000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (9/16) (145/256) (114661/8192) (2627715/16777216) (7251220907/10000000000) (2290730361/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (145/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-111/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11329599/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3256585243/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6490607223/10000000000) := imul_px (-3256585243/5000000000) (-6490607223/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-467269989/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1846722453/10000000000) := imul_px (-467269989/2500000000) (-1846722453/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1743414757/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3509392777/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-467269989/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1846722453/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4502413/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2552229391/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5075921181/10000000000) := imul_px (-2552229391/5000000000) (-5075921181/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (431215663/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1751890073/10000000000) := imul_nn (431215663/2500000000) (1751890073/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-404407317/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-391632101/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-18027163/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4741619/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3825421/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (773432287/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3899877089/10000000000) := imul_nn (773432287/2000000000) (3899877089/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2398091347/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2429949403/10000000000) := imul_nn (2398091347/10000000000) (2429949403/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2249532167/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (466669737/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2253874043/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2335117023/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3371233/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3478668683/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1722469759/5000000000) := imul_px (-3478668683/10000000000) (-1722469759/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2082683023/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81986547/400000000) := imul_px (-2082683023/10000000000) (-81986547/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-307284129/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1111590833/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8559551/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (71363337/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3040465/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (72383103/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (18228863/50000000) := imul_nn (72383103/200000000) (18228863/50000000) hp6 hc6 (by norm_num)
  have hi6 : (-99228767/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-43572157/2500000000) := imul_px (-99228767/5000000000) (-43572157/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1195009317/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2534181767/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-13633257/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1389559/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2786255/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1719257009/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-337419883/2000000000) := imul_px (-1719257009/10000000000) (-337419883/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2849734153/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2882949293/10000000000) := imul_nn (2849734153/10000000000) (2882949293/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (5366093/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (52942647/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2822467639/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2994114013/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1291647/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-523247873/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2060115637/10000000000) := imul_px (-523247873/2500000000) (-2060115637/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-288457531/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2274537861/10000000000) := imul_px (-288457531/1250000000) (-2274537861/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1422229867/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-242606657/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (514807391/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (89947019/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4833155/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1136105801/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1152737583/5000000000) := imul_nn (1136105801/5000000000) (1152737583/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1786148233/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1753355241/10000000000) := imul_px (-1786148233/10000000000) (-1753355241/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (169996347/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1092441881/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-635670421/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1033779089/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4553165/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (462734963/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1883105059/10000000000) := imul_nn (462734963/2500000000) (1883105059/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1970389823/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1001353561/5000000000) := imul_nn (1970389823/10000000000) (1001353561/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2700921587/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (148777347/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (699048981/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (968928033/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4313883/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-715817037/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1400297743/10000000000) := imul_px (-715817037/5000000000) (-1400297743/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2144750589/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1088422791/5000000000) := imul_nn (2144750589/10000000000) (1088422791/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1269287513/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1575249197/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (284379957/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (629154723/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (64163/262144) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt88.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2410356697/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1191254519/5000000000) := imul_px (-2410356697/10000000000) (-1191254519/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-283145953/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-27058081/500000000) := imul_px (-283145953/5000000000) (-27058081/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-8914603/78125000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-807259841/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (142344229/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (520922399/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3924417/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-266425523/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-50768429/1000000000) := imul_px (-266425523/5000000000) (-50768429/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2306394327/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1139436297/5000000000) := imul_px (-2306394327/10000000000) (-1139436297/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-167392023/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1314944131/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-28886663/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (325739401/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1881549/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (405932771/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (413657083/2500000000) := imul_nn (405932771/2500000000) (413657083/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-781728689/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-766338787/5000000000) := imul_px (-781728689/5000000000) (-766338787/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-25094573/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (339684201/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1592344041/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1206938173/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (56545/262144) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt91.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (105400037/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1067309099/5000000000) := imul_nn (105400037/500000000) (1067309099/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (437766999/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (231055197/5000000000) := imul_nn (437766999/10000000000) (231055197/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1028905797/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2474302399/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-577288521/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-744827779/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (872245/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt92.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (910535177/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (469292487/5000000000) := imul_nn (910535177/10000000000) (469292487/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (930412433/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1890046399/10000000000) := imul_nn (930412433/5000000000) (1890046399/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2968346771/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3412887373/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (44140489/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (57260931/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3371209/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-782828181/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-756018157/10000000000) := imul_px (-782828181/10000000000) (-756018157/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1854262183/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1882494121/10000000000) := imul_nn (1854262183/10000000000) (1882494121/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (218551859/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (83027163/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2560510007/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3027712741/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1631907/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt94.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt94.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt94.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt94.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1830419053/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-901404763/5000000000) := imul_px (-1830419053/10000000000) (-901404763/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (713431067/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (73933663/1000000000) := imul_nn (713431067/10000000000) (73933663/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (355099537/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (85405969/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1636970537/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3767049371/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1582689/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt95.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt95.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt95.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt95.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-889185269/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-875553529/5000000000) := imul_px (-889185269/5000000000) (-875553529/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-1136789/16000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-8561241/125000000) := imul_px (-1136789/16000000) (-8561241/125000000) hp19 hs19 (by norm_num)
  have hS19 : (-1423271001/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-112130921/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2563447949/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3082150091/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3074737/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt96.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt96.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt96.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt96.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-858124661/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-831622073/10000000000) := imul_px (-858124661/10000000000) (-831622073/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-82619331/500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-101539237/625000000) := imul_px (-82619331/500000000) (-101539237/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-1140697831/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1728669441/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (911061329/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1457522299/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1495465/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt97.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt97.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt97.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt97.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (356429873/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (75858737/2000000000) := imul_nn (356429873/10000000000) (75858737/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1767663599/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-108930521/625000000) := imul_px (-1767663599/10000000000) (-108930521/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-1924965789/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-337343939/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-85660227/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-285366037/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2913151/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt98.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt98.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt98.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt98.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1307644079/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1335452773/10000000000) := imul_nn (1307644079/10000000000) (1335452773/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-231257253/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-282196913/2500000000) := imul_px (-231257253/2000000000) (-282196913/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-61732171/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13922983/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-402577707/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1414153689/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (177545/1048576) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt99.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt99.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt99.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt99.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1685450679/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1707919261/10000000000) := imul_nn (1685450679/10000000000) (1707919261/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-8190857/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1121873/78125000) := imul_px (-8190857/500000000) (-1121873/78125000) hp23 hs23 (by norm_num)
  have hS23 : (1068128969/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (846998139/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-87068227/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1557753433/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (693265/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt100.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt100.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt100.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt100.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1441916901/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (91793419/625000000) := imul_nn (1441916901/10000000000) (91793419/625000000) hp24 hc24 (by norm_num)
  have hi24 : (99049337/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (818106071/10000000000) := imul_nn (99049337/1250000000) (818106071/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (251004587/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1581345491/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1384310979/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-369823681/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2709677/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt101.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt101.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt101.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt101.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (379212947/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (783337501/10000000000) := imul_nn (379212947/5000000000) (783337501/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (708901683/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (722004907/5000000000) := imul_nn (708901683/5000000000) (722004907/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (817117941/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3946028483/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (33492387/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (176090613/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1325073/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1342047/8388608) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt102.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt102.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt102.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt102.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-24090657/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-77552611/10000000000) := imul_px (-24090657/2500000000) (-77552611/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1576742211/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (199742527/1250000000) := imul_nn (1576742211/10000000000) (199742527/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (198256821/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (120889871/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (805117299/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (575575667/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (162131/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (47237993861601751603/1024000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252539/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4411/2048) (5893/1048576) (by norm_num) hx27
  have hc27r : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2729203887/5000000000) := cos_encl2 _ (4411/2048) (isub (-694040899/1250000000) (-2729203887/5000000000) (imul_py (-1101082191/2000000000) (-5505324011/10000000000) pt103.1 hd27.1 (by norm_num)) (imul_px (-46916237/10000000000) (46916237/10000000000) pt103.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (32730551/39062500) := sin_encl2 _ (4411/2048) (iadd (831700837/1000000000) (32730551/39062500) (imul_nn (1669589759/2000000000) (8348080631/10000000000) pt103.2 hd27.1 (by norm_num)) (imul_nx (-1237617/400000000) (1237617/400000000) pt103.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2729203887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (32730551/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-869627801/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-843979941/10000000000) := imul_px (-869627801/10000000000) (-843979941/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (321494313/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (262471191/2000000000) := imul_nn (321494313/2500000000) (262471191/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (460496267/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3024495931/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (57924237/200000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3614658623/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2541207/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1287253/8388608) := rpow_mid 28 (by norm_num) rp105 rp106 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (191036950670545298269/4096000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2786673/1048576) (2798223/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (2727/1024) (5775/1048576) (by norm_num) hx28
  have hc28r : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851341011/10000000000) := cos_encl2 _ (2727/1024) (isub (-445109719/500000000) (-8851341011/10000000000) (imul_py (-887683501/1000000000) (-8876700381/10000000000) pt104.1 hd28.1 (by norm_num)) (imul_px (-2535937/1000000000) (2535937/1000000000) pt104.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1163357539/2500000000) := sin_encl2 _ (2727/1024) (iadd (455558253/1000000000) (1163357539/2500000000) (imul_nn (2302235713/5000000000) (230227063/500000000) pt104.2 hd28.1 (by norm_num)) (imul_nx (-763889/156250000) (763889/156250000) pt104.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8851341011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1163357539/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-683032061/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1340692623/10000000000) := imul_px (-683032061/5000000000) (-1340692623/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (43126487/625000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (178520141/2500000000) := imul_nn (43126487/625000000) (178520141/2500000000) hp28 hs28 (by norm_num)
  have hS28 : (936417213/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (420950827/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1793117821/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4328739187/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2491197/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2524187/16777216) := rpow_mid 29 (by norm_num) rp108 rp109 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (48262188395246328251/1024000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3301693/1048576) (3313347/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (1615/512) (5827/1048576) (by norm_num) hx29
  have hc29r : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2499583167/2500000000) := cos_encl2 _ (1615/512) (isub (-2499974747/2500000000) (-2499583167/2500000000) (imul_py (-399967721/400000000) (-9999038631/10000000000) pt107.1 hd29.1 (by norm_num)) (imul_nx (-705963/10000000000) (705963/10000000000) pt107.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14294143/2000000000) := sin_encl2 _ (1615/512) (iadd (-45651229/2500000000) (-14294143/2000000000) (imul_py (-127038797/10000000000) (-63518417/5000000000) pt107.2 hd29.1 (by norm_num)) (imul_nx (-55566119/10000000000) (55566119/10000000000) pt107.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2499583167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-14294143/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-752258749/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-296924309/2000000000) := imul_px (-752258749/5000000000) (-296924309/2000000000) hp29 hc29 (by norm_num)
  have hi29 : (-27473507/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-2122493/2000000000) := imul_px (-27473507/10000000000) (-2122493/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-113620057/2000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (199181763/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (711752427/2000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2159063361/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-43571011/5000000000) (1988351/80000000) hM hS29 (by norm_num)
  have e2 := imul_nn (49810940571/10000000000) (15113443527/2500000000) hT hI29 (by norm_num)
  have e3 := icmul (-21815503721/5000000000) (-8610804961/2000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (6092791107/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (8824146589/5000000000) := iadd (6092791107/10000000000) (8824146589/5000000000) (iadd (49723798549/10000000000) (60702317983/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-795340399/1000000000) (1394272341/5000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1889180441/10000000000) (-1543057019/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (-796731703/10000000000) (-61552297/2000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-3051292743/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2737228413/5000000000) := isub (-3051292743/5000000000) (2737228413/5000000000) (isub (-6410346971/10000000000) (4677725123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (145/256) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (643722623/10000000000) (329113203/5000000000) hM hr29 (by norm_num)
  have u2 := imul_px (-192314549/5000000000) (-37134883/2500000000) hT hi29 (by norm_num)
  have hY := iadd (10363741/400000000) (254843437/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5265811243/2500000000) (-5194952117/2500000000) hT hr29 (by norm_num)
  have v2 := imul_nx (2300749/5000000000) (600983/500000000) hM hi29 (by norm_num)
  have hYI := isub (-2634408079/1250000000) (-10392204983/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154876709/625000000) (-2438964843/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122654876709/625000000) (-1961516221909/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8747940063/5000000000) (119/64) hT h2s (by norm_num)
  have g1 := imul_nx (291210924391/10000000000) (147629126579/5000000000) hw hr29 (by norm_num)
  have g2 := imul_px (-51083553/10000000000) (-18567441/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (145579920419/5000000000) (295239685717/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2797462223/10000000000) (-1298738029/5000000000) hwi hr29 (by norm_num)
  have g4 := imul_nx (83266089/400000000) (5391615383/10000000000) hw hi29 (by norm_num)
  have hZI := isub (-4094538803/5000000000) (-4679128283/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6674613879/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (9183568159/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (266630479/625000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (3999660843/2500000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6674613879/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (266630479/625000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (9/16) (145/256) (14) (2524187/16777216) (6674613879/10000000000) (266630479/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp110 rp111 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6499761161/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6477864191/10000000000) := imul_px (-6499761161/10000000000) (-6477864191/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1847158169/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-114182621/625000000) := imul_px (-1847158169/10000000000) (-114182621/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3500238839/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3522135809/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1847158169/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-114182621/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1015188807/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5047240777/10000000000) := imul_px (-1015188807/2000000000) (-5047240777/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1736884989/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (882275401/5000000000) := imul_nn (1736884989/10000000000) (882275401/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-393926299/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-190638121/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5513659/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-31185567/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp114 rp115 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (192850153/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3889116103/10000000000) := imul_nn (192850153/500000000) (3889116103/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1184244227/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (59987069/250000000) := imul_nn (1184244227/5000000000) (59987069/250000000) hp4 hs4 (by norm_num)
  have hS4 : (285162233/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (472802227/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1129107637/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1168555813/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3466733257/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3433452133/10000000000) := imul_px (-3466733257/10000000000) (-3433452133/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1026306699/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2020191399/10000000000) := imul_px (-1026306699/5000000000) (-2020191399/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1185435393/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-534720499/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (51400469/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (316920227/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (898178647/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3619251939/10000000000) := imul_nn (898178647/2500000000) (3619251939/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-21811033/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-194299349/10000000000) := imul_px (-21811033/1000000000) (-194299349/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (481455839/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2549810941/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6254227/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (61310439/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp120 rp121 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-168830299/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-828039599/5000000000) := imul_px (-168830299/1000000000) (-828039599/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1419368099/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (143594001/500000000) := imul_nn (1419368099/5000000000) (143594001/500000000) hp7 hs7 (by norm_num)
  have hS7 : (143795241/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (893731743/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (88319617/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1497250449/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp122 rp123 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-261450027/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-514720383/2500000000) := imul_px (-261450027/1250000000) (-514720383/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2274892579/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2241970059/10000000000) := imul_px (-2274892579/10000000000) (-2241970059/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1372624011/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1165149789/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (110267033/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (752530839/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp124 rp125 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (280002527/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1136360681/5000000000) := imul_nn (280002527/1250000000) (1136360681/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-89364509/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1755109223/10000000000) := imul_px (-89364509/500000000) (-1755109223/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (173479241/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1107571573/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-247191003/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-62661149/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp126 rp127 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (462115187/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (940444547/5000000000) := imul_nn (462115187/2500000000) (940444547/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (969448689/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (98570829/500000000) := imul_nn (969448689/5000000000) (98570829/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2715856953/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2988460667/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (702942363/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (242209549/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp128 rp129 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-87520999/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-273911859/2000000000) := imul_px (-87520999/625000000) (-273911859/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1068203967/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (108401817/500000000) := imul_nn (1068203967/5000000000) (108401817/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1315520969/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (404725343/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2839350297/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (392109317/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2391542381/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-590990941/2500000000) := imul_px (-2391542381/10000000000) (-590990941/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-270646151/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-64503583/1250000000) := imul_px (-270646151/5000000000) (-64503583/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-269005353/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-93132799/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (459611599/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (163802867/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp132 rp133 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-547771209/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-522250371/10000000000) := imul_px (-547771209/10000000000) (-522250371/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1139451789/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-225142301/1000000000) := imul_px (-1139451789/5000000000) (-225142301/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1623792621/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1267312763/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (19154417/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (184711431/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp134 rp135 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (797097583/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (812497659/5000000000) := imul_nn (797097583/5000000000) (812497659/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-39024199/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1530240793/10000000000) := imul_px (-39024199/250000000) (-1530240793/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5919491/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (71536511/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1541813543/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1160817931/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp136 rp137 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1044887059/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2115863971/10000000000) := imul_nn (1044887059/5000000000) (2115863971/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (207530633/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (438414511/10000000000) := imul_nn (207530633/5000000000) (438414511/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2060176663/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1236773263/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1126752277/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-36120171/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (918102957/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (18908789/200000000) := imul_nn (918102957/10000000000) (18908789/200000000) hp16 hc16 (by norm_num)
  have hi16 : (1832310481/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (930514189/5000000000) := imul_nn (1832310481/10000000000) (930514189/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (148913981/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (427373247/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (176389551/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (569312479/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp140 rp141 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-47253209/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-145939309/2000000000) := imul_px (-47253209/625000000) (-145939309/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1841249569/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1869062897/10000000000) := imul_nn (1841249569/10000000000) (1869062897/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (555557069/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2689289431/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2546807773/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (601537571/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-72128301/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-887875791/5000000000) := imul_px (-72128301/400000000) (-887875791/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (180476943/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (747815707/10000000000) := imul_nn (180476943/2500000000) (747815707/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (419020751/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (913537849/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (653743109/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1877751781/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp144 rp145 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1764680251/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1737737429/10000000000) := imul_px (-1764680251/10000000000) (-1737737429/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-68534323/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-659954949/10000000000) := imul_px (-68534323/1000000000) (-659954949/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2691319/20000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-41209979/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (516674463/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3095548613/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp146 rp147 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-432070411/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-209374417/2500000000) := imul_px (-432070411/5000000000) (-209374417/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1625055599/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-49917891/312500000) := imul_px (-1625055599/10000000000) (-49917891/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1104900161/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-51928039/312500000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (239579179/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1498176101/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp148 rp149 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (335714369/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (178698061/5000000000) := imul_nn (335714369/10000000000) (178698061/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1750088289/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1725894341/10000000000) := imul_px (-1750088289/10000000000) (-1725894341/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1874085953/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-652150563/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-791771573/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-1423239/62500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp150 rp151 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (320058443/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1307857099/10000000000) := imul_nn (320058443/2500000000) (1307857099/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1155843107/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1128462987/10000000000) := imul_px (-1155843107/10000000000) (-1128462987/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-593852181/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (3555973/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-48690367/250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1356181227/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp152 rp153 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1663128953/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (421369947/2500000000) := imul_nn (1663128953/10000000000) (421369947/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-89916923/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-159829819/10000000000) := imul_px (-89916923/5000000000) (-159829819/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (267319193/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1689035761/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1063724263/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-758005523/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2773065/16777216) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (14326427/100000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (182372201/1250000000) := imul_nn (14326427/100000000) (182372201/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (19180761/250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (792429617/10000000000) := imul_nn (19180761/250000000) (792429617/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (156369967/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3148013369/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-680109043/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-723581429/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1354841/8388608) := rpow_mid 25 (by norm_num) rp156 rp157 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (190961353/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (197231007/2500000000) := imul_nn (190961353/2500000000) (197231007/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (278339569/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1417841751/10000000000) := imul_nn (278339569/2000000000) (1417841751/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (816441221/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3936937397/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (31479759/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (347130161/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2650151/16777216) := rpow_mid 26 (by norm_num) rp158 rp159 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-78206929/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-5982813/1000000000) := imul_px (-78206929/10000000000) (-5982813/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (2433939/15625000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (315695003/2000000000) := imul_nn (2433939/15625000) (315695003/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (637511591/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3877109267/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1589200719/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2272735337/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1681090347/10000000000) (-85603363/625000000) hM hS26 (by norm_num)
  have e2 := imul_nn (22238334377/10000000000) (15905402007/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (-1016690077/5000000000) (-77776569/500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (4630965969/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (14442809413/5000000000) := iadd (4630965969/2500000000) (14442809413/5000000000) (iadd (2055724403/1000000000) (15220575103/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8920959927/2000000000) (2713337559/500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-492721919/5000000000) (-682859683/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (31641207/7812500) (4104035039/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (33182101/78125000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (7375725029/5000000000) := isub (33182101/78125000) (7375725029/5000000000) (isub (22643829659/5000000000) (27626097509/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (25707399/10000000000) (8477509/2500000000) hM hr26 (by norm_num)
  have u2 := imul_nn (21797825259/10000000000) (22093447717/10000000000) hT hi26 (by norm_num)
  have hY := iadd (10911766329/5000000000) (22127357753/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-273659811/2500000000) (-167439889/2000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-342208451/5000000000) (-26773329/400000000) hM hi26 (by norm_num)
  have hYI := isub (-425306019/10000000000) (-152782543/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961550096423/10000000000) (-1960588508247/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (18584995269/10000000000) (19682865143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (5864917207/5000000000) (15340680913/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2895023667/10000000000) (1553445543/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (14624858081/10000000000) (18447571999/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-38483411/2500000000) (-111190551/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-77406445447/2500000000) (-305404981323/10000000000) hw hi26 (by norm_num)
  have hZI := isub (305251047679/10000000000) (309514591237/10000000000) g3 g4 (by norm_num)
  have hPR2 : (938382443/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (18032979331/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5302068941/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3191227403/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (938382443/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5302068941/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (145/256) (73/128) (114661/8192) (2650151/16777216) (938382443/1250000000) (5302068941/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (145/256) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-111/256) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2832401/4194304) := rpow_mid 2 (by norm_num) rp110 rp111 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6495559623/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1618264189/2500000000) := imul_px (-6495559623/10000000000) (-1618264189/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1864026179/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-920864477/5000000000) := imul_px (-1864026179/10000000000) (-920864477/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3504440377/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (881735811/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1864026179/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-920864477/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9004831/16777216) := rpow_mid 3 (by norm_num) rp112 rp113 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5082600087/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5054184771/10000000000) := imul_px (-5082600087/10000000000) (-5054184771/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1717476343/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1744387999/10000000000) := imul_nn (1717476343/10000000000) (1744387999/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-157815971/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1527241527/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-36637459/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-19468191/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7650847/16777216) := rpow_mid 4 (by norm_num) rp114 rp115 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (120196141/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3878815677/10000000000) := imul_nn (120196141/312500000) (3878815677/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1192570129/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2416826383/10000000000) := imul_nn (1192570129/5000000000) (2416826383/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1134058401/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (47031483/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1119295211/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (579871357/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6742471/16777216) := rpow_mid 5 (by norm_num) rp116 rp117 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3456867637/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-855837397/2500000000) := imul_px (-3456867637/10000000000) (-855837397/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2069630711/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2036818139/10000000000) := imul_px (-2069630711/10000000000) (-2036818139/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-237750167/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-535887719/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (168959711/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (282667289/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6080935/16777216) := rpow_mid 6 (by norm_num) rp118 rp119 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3593913023/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3620344779/10000000000) := imul_nn (3593913023/10000000000) (3620344779/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-197073371/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-43268259/2500000000) := imul_px (-197073371/10000000000) (-43268259/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (601290547/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2548569341/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1405683/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (109594253/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5572515/16777216) := rpow_mid 7 (by norm_num) rp120 rp121 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-170623789/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-837162053/5000000000) := imul_px (-170623789/1000000000) (-837162053/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1414077483/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (715279521/2500000000) := imul_nn (1414077483/5000000000) (715279521/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (349462149/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (174849047/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1400020653/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2970712337/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5166593/16777216) := rpow_mid 8 (by norm_num) rp122 rp123 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2076059047/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2043449579/10000000000) := imul_px (-2076059047/10000000000) (-2043449579/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1144495559/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2256137157/10000000000) := imul_px (-1144495559/5000000000) (-2256137157/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1377134749/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-146150543/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (127762547/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (35728759/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (604145/2097152) := rpow_mid 9 (by norm_num) rp124 rp125 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1126396439/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2285772207/10000000000) := imul_nn (1126396439/5000000000) (2285772207/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-442720881/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-434592689/2500000000) := imul_px (-442720881/2500000000) (-434592689/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (875658129/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1116567863/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-157479167/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-127974447/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2276585/8388608) := rpow_mid 10 (by norm_num) rp126 rp127 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1834366147/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (116640219/625000000) := imul_nn (1834366147/10000000000) (116640219/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1952746537/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (496193659/2500000000) := imul_nn (1952746537/10000000000) (496193659/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (677506069/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2982811367/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (692913201/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (48048953/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (134809/524288) := rpow_mid 11 (by norm_num) rp128 rp129 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-177285863/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-27744851/200000000) := imul_px (-177285863/1250000000) (-27744851/200000000) hp11 hc11 (by norm_num)
  have hi11 : (2124754747/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1078275391/5000000000) := imul_nn (2124754747/10000000000) (1078275391/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (322934343/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1595568817/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (704416987/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1558764921/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4106437/16777216) := rpow_mid 12 (by norm_num) rp130 rp131 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt88.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2387073293/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1179747329/5000000000) := imul_px (-2387073293/10000000000) (-1179747329/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-560821677/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-535934149/10000000000) := imul_px (-560821677/10000000000) (-535934149/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1095335921/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-763925841/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2256846271/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2581595693/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1962211/8388608) := rpow_mid 13 (by norm_num) rp132 rp133 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-105507771/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-502622993/10000000000) := imul_px (-105507771/2000000000) (-502622993/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2283401019/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-45123073/200000000) := imul_px (-2283401019/10000000000) (-45123073/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-202859347/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-633274417/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-6638687/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (325442043/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3763103/16777216) := rpow_mid 14 (by norm_num) rp134 rp135 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1607078241/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1637658597/10000000000) := imul_nn (1607078241/10000000000) (1637658597/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-773711343/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-189619821/1250000000) := imul_px (-773711343/5000000000) (-189619821/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-3159307/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (371109763/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-786988717/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-47660661/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3618885/16777216) := rpow_mid 15 (by norm_num) rp136 rp137 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt91.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2085819107/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2112156489/10000000000) := imul_nn (2085819107/10000000000) (2112156489/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (86632111/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (114311949/2500000000) := imul_nn (86632111/2000000000) (114311949/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (517505643/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (620816563/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1140816879/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-734268729/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3488985/16777216) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt92.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (900726969/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (14507413/156250000) := imul_nn (900726969/10000000000) (14507413/156250000) hp16 hc16 (by norm_num)
  have hi16 : (1840780217/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1869686609/10000000000) := imul_nn (1840780217/10000000000) (1869686609/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2970749541/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (852935171/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (349981669/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (28385447/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1685607/8388608) := rpow_mid 17 (by norm_num) rp140 rp141 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-387106129/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-74769709/1000000000) := imul_px (-387106129/5000000000) (-74769709/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1833853363/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1861775111/10000000000) := imul_nn (1833853363/10000000000) (1861775111/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2196537283/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1332021797/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2533816701/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2997192991/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3263819/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt94.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt94.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt94.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt94.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-361973783/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-356513859/2000000000) := imul_px (-361973783/2000000000) (-356513859/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (352710671/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (91379511/1250000000) := imul_nn (352710671/5000000000) (91379511/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (24166773/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (881474299/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3239238043/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3728229079/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3165383/16777216) := rpow_mid 19 (by norm_num) rp144 rp145 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt95.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt95.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt95.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt95.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-219754211/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1731081543/10000000000) := imul_px (-219754211/1250000000) (-1731081543/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-175592041/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-169266707/2500000000) := imul_px (-175592041/2500000000) (-169266707/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-34284133/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-212401811/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2536869879/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3051162251/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1537371/8388608) := rpow_mid 20 (by norm_num) rp146 rp147 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt96.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt96.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt96.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt96.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-848141133/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-410973557/5000000000) := imul_px (-848141133/10000000000) (-410973557/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1633162551/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-401431783/2500000000) := imul_px (-1633162551/10000000000) (-401431783/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2219506453/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-835777179/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (14120427/156250000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1445435119/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2990935/16777216) := rpow_mid 21 (by norm_num) rp148 rp149 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt97.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt97.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt97.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt97.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (88054033/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (93702383/2500000000) := imul_nn (88054033/2500000000) (93702383/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-349353123/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1722283779/10000000000) := imul_px (-349353123/2000000000) (-1722283779/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1867290321/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-648372413/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-843058287/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-13842433/500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (728289/4194304) := rpow_mid 22 (by norm_num) rp150 rp151 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt98.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt98.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt98.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt98.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (645975011/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1319425309/10000000000) := imul_nn (645975011/5000000000) (1319425309/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1142409071/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-111524019/1000000000) := imul_px (-1142409071/10000000000) (-111524019/1000000000) hp22 hs22 (by norm_num)
  have hS22 : (-575340299/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (22680483/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-992733679/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-27841777/200000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2840725/16777216) := rpow_mid 23 (by norm_num) rp152 rp153 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt99.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt99.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt99.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt99.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (332986629/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (105445521/625000000) := imul_nn (332986629/2000000000) (105445521/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-80911477/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-70925829/5000000000) := imul_px (-80911477/5000000000) (-70925829/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (544796423/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1709808819/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-268411289/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-383485127/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2773065/16777216) := rpow_mid 24 (by norm_num) rp154 rp155 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt100.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt100.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt100.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt100.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1424127057/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (725287357/5000000000) := imul_nn (1424127057/10000000000) (725287357/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (39130921/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (161602541/2000000000) := imul_nn (39130921/500000000) (161602541/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2513719903/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3160383533/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-341167973/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-725927803/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1354841/8388608) := rpow_mid 25 (by norm_num) rp156 rp157 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt101.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt101.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt101.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt101.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (748949479/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (154709933/2000000000) := imul_nn (748949479/10000000000) (154709933/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (140008813/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (5570183/39062500) := imul_nn (140008813/1000000000) (5570183/39062500) hp25 hs25 (by norm_num)
  have hS25 : (1631334691/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1966966599/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (17708119/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (140007809/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2650151/16777216) := rpow_mid 26 (by norm_num) rp158 rp159 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt102.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt102.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt102.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt102.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-23786007/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-19142961/2500000000) := imul_px (-23786007/2500000000) (-19142961/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1556801983/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (197216587/1250000000) := imul_nn (1556801983/10000000000) (197216587/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (1583762677/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1928680677/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1592218221/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2277771741/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2594101/16777216) := rpow_mid 27 (by norm_num) rp160 rp161 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (47237993861601751603/1024000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252539/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4411/2048) (5893/1048576) (by norm_num) hx27
  have hc27r : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2729203887/5000000000) := cos_encl2 _ (4411/2048) (isub (-694040899/1250000000) (-2729203887/5000000000) (imul_py (-1101082191/2000000000) (-5505324011/10000000000) pt103.1 hd27.1 (by norm_num)) (imul_px (-46916237/10000000000) (46916237/10000000000) pt103.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (32730551/39062500) := sin_encl2 _ (4411/2048) (iadd (831700837/1000000000) (32730551/39062500) (imul_nn (1669589759/2000000000) (8348080631/10000000000) pt103.2 hd27.1 (by norm_num)) (imul_nx (-1237617/400000000) (1237617/400000000) pt103.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2729203887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (32730551/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-858503433/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-833183969/10000000000) := imul_px (-858503433/10000000000) (-833183969/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1269527367/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1295568163/10000000000) := imul_nn (1269527367/10000000000) (1295568163/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2309021921/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (604835477/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (715436397/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (13958359/39062500) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (635303/4194304) := rpow_mid 28 (by norm_num) rp162 rp163 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (191036950670545298269/4096000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2786673/1048576) (2798223/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (2727/1024) (5775/1048576) (by norm_num) hx28
  have hc28r : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851341011/10000000000) := cos_encl2 _ (2727/1024) (isub (-445109719/500000000) (-8851341011/10000000000) (imul_py (-887683501/1000000000) (-8876700381/10000000000) pt104.1 hd28.1 (by norm_num)) (imul_px (-2535937/1000000000) (2535937/1000000000) pt104.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1163357539/2500000000) := sin_encl2 _ (2727/1024) (iadd (455558253/1000000000) (1163357539/2500000000) (imul_nn (2302235713/5000000000) (230227063/500000000) pt104.2 hd28.1 (by norm_num)) (imul_nx (-763889/156250000) (763889/156250000) pt104.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8851341011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1163357539/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-674198961/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-165419341/1250000000) := imul_px (-674198961/5000000000) (-165419341/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (340550187/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (704845939/10000000000) := imul_nn (340550187/5000000000) (704845939/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (960623999/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1700822657/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1771422981/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4278185843/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-368733037/5000000000) (-103192031/2500000000) hM hS28 (by norm_num)
  have e2 := imul_nn (49588166607/10000000000) (29947300901/5000000000) hT hI28 (by norm_num)
  have e3 := icmul (-4719392727/1250000000) (-1157935387/312500000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (11095558717/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (11213950647/5000000000) := iadd (11095558717/10000000000) (11213950647/5000000000) (iadd (48850700533/10000000000) (29740916839/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6722784933/5000000000) (11905758599/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1854994643/10000000000) (-95144789/625000000) hM hI28 (by norm_num)
  have f3 := icmul (2383851309/1250000000) (4933921573/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-2383899901/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (6595701369/10000000000) := isub (-2383899901/5000000000) (6595701369/10000000000) (isub (1496788649/1000000000) (25666511841/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (145/256) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (17/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (71078623/1250000000) (36541057/625000000) hM hr28 (by norm_num)
  have u2 := imul_nn (4766580199/5000000000) (4933921573/5000000000) hT hi28 (by norm_num)
  have hY := iadd (5050894691/5000000000) (5226250029/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4719392727/2500000000) (-18522604549/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-152808397/5000000000) (-73165079/2500000000) hM hi28 (by norm_num)
  have hYI := isub (-72597307/39062500) (-3643397551/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-618209839/2500000000) (-486755371/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490618209839/2500000000) (-1961511033921/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9294686317/5000000000) (63/32) hT h2s (by norm_num)
  have g1 := imul_nx (64894372519/2500000000) (264619429857/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (253224573/2000000000) (1387665443/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (260843612941/10000000000) (2660070953/100000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2654658409/10000000000) (-307504177/1250000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-69162050561/5000000000) (-3339964747/250000000) hw hi28 (by norm_num)
  have hZI := isub (130943931471/10000000000) (67932033853/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1661407241/2500000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (18168694387/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1182602039/2500000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (1629251401/1000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1661407241/2500000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1182602039/2500000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (145/256) (73/128) (14) (635303/4194304) (1661407241/2500000000) (1182602039/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt164.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt164.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt164.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt164.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3245233501/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1293608729/2000000000) := imul_px (-3245233501/5000000000) (-1293608729/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-362962179/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1792425749/10000000000) := imul_px (-362962179/2000000000) (-1792425749/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1754766499/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (706391271/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-362962179/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1792425749/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp168 rp169 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt167.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt167.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt167.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt167.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1260577003/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-501345867/1000000000) := imul_px (-1260577003/2500000000) (-501345867/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (352710029/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (358343083/2000000000) := imul_nn (352710029/2000000000) (358343083/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-766387507/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-296300463/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-205043/40000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-355167/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (964478691/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3890033093/10000000000) := imul_nn (964478691/2500000000) (3890033093/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (579929067/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2350828041/10000000000) := imul_nn (579929067/2500000000) (2350828041/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9300559/40000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1204265389/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1134227759/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2350117707/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp174 rp175 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt173.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt173.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt173.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt173.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3466242873/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-686755329/2000000000) := imul_px (-3466242873/10000000000) (-686755329/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-500571843/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1971100607/10000000000) := imul_px (-500571843/2500000000) (-1971100607/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1141103123/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1025245867/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (133084073/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3790171/100000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt176.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt176.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt176.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt176.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (445614349/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1795731287/5000000000) := imul_nn (445614349/1250000000) (1795731287/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-129171731/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-117541589/5000000000) := imul_px (-129171731/5000000000) (-117541589/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2423811669/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2566216707/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1956171/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (71966961/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt179.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt179.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt179.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt179.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1637801457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-321250687/2000000000) := imul_px (-1637801457/10000000000) (-321250687/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2839000207/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2871634217/10000000000) := imul_nn (2839000207/10000000000) (2871634217/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (196502553/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (119995409/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2846824891/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3015568139/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt182.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt182.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt182.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt182.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2105215133/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2072556243/10000000000) := imul_px (-2105215133/10000000000) (-2072556243/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-445640809/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2195417033/10000000000) := imul_px (-445640809/2000000000) (-2195417033/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1319204921/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1112592971/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (309310423/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (410075553/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp186 rp187 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt185.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt185.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt185.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt185.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (68596563/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (556790233/2500000000) := imul_nn (68596563/312500000) (556790233/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1804406641/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1772876381/10000000000) := imul_px (-1804406641/10000000000) (-1772876381/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (175177019/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1114567961/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-237157159/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-38109011/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt188.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt188.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt188.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt188.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (930464449/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1893260039/10000000000) := imul_nn (930464449/5000000000) (1893260039/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (94663891/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1925638803/10000000000) := imul_nn (94663891/500000000) (1925638803/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2736813993/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (751957/2500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28299681/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (121614191/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp192 rp193 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt191.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt191.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt191.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt191.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1353361457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-661873337/5000000000) := imul_px (-1353361457/10000000000) (-661873337/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2137933523/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2168730381/10000000000) := imul_nn (2137933523/10000000000) (2168730381/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (172931567/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (842040663/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (711356387/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3141643909/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp195 rp196 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt194.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt194.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt194.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt194.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-475289869/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2349376947/10000000000) := imul_px (-475289869/2000000000) (-2349376947/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62238853/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-47317819/1000000000) := imul_px (-62238853/1250000000) (-47317819/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-992996809/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-665295621/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (586878681/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2668465719/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt197.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt197.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt197.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt197.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-144831669/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-277167721/5000000000) := imul_px (-144831669/2500000000) (-277167721/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1123565661/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2219830369/10000000000) := imul_px (-1123565661/5000000000) (-2219830369/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-314464697/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1219631063/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (50191701/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8972707/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt200.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt200.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt200.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt200.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (387751583/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1580899691/10000000000) := imul_nn (387751583/2500000000) (1580899691/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1572456797/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1542576111/10000000000) := imul_px (-1572456797/10000000000) (-1542576111/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-21317153/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (90317157/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-294414679/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1093940761/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt203.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt203.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt203.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt203.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2075116761/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2100839631/10000000000) := imul_nn (2075116761/10000000000) (2100839631/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (18637769/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (49553723/1250000000) := imul_nn (18637769/500000000) (49553723/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (256724951/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2462108259/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-219863603/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-697510977/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt206.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt206.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt206.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt206.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (117708713/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (969267657/10000000000) := imul_nn (117708713/1250000000) (969267657/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (897501017/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (364744753/2000000000) := imul_nn (897501017/5000000000) (364744753/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2925263/9765625) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (857843979/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (695684019/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (281553197/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt209.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt209.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt209.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt209.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-713213839/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-171961453/2500000000) := imul_px (-713213839/10000000000) (-171961453/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (458619131/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (372325281/2000000000) := imul_nn (458619131/2500000000) (372325281/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2282255473/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (342941263/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2530160543/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2987839193/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt212.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt212.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt212.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt212.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1768900249/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1741567641/10000000000) := imul_px (-1768900249/10000000000) (-1741567641/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (373612957/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (193279181/2500000000) := imul_nn (373612957/5000000000) (193279181/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (64169403/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1001962463/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3277386457/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3760955917/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp216 rp217 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt215.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt215.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt215.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt215.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1756756231/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-432575127/2500000000) := imul_px (-1756756231/10000000000) (-432575127/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-161077361/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-619434823/10000000000) := imul_px (-161077361/2500000000) (-619434823/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1243401007/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-145667609/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2633077013/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1570760547/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt218.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt218.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt218.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt218.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-442796349/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-429832091/5000000000) := imul_px (-442796349/5000000000) (-429832091/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-158889613/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-3123481/20000000) := imul_px (-158889613/1000000000) (-3123481/20000000) hp20 hs20 (by norm_num)
  have hS20 : (-425798741/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1588002227/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1044180883/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (789890297/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp222 rp223 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt221.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt221.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt221.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt221.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (297384217/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (318636409/10000000000) := imul_nn (297384217/10000000000) (318636409/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-867893981/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-428029723/2500000000) := imul_px (-867893981/5000000000) (-428029723/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-114475593/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-634682909/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-691607079/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-66169149/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp225 rp226 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt224.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt224.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt224.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt224.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (620975687/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (253878007/2000000000) := imul_nn (620975687/5000000000) (253878007/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1167456023/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1140166723/10000000000) := imul_px (-1167456023/10000000000) (-1140166723/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-294829057/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (24217/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-929531551/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1272505021/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp228 rp229 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt227.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt227.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt227.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt227.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (819486077/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1661301749/10000000000) := imul_nn (819486077/5000000000) (1661301749/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-42289323/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-191839989/10000000000) := imul_px (-42289323/2000000000) (-191839989/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (26232851/250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (830662983/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2070509717/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-146434501/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-356925501/5000000000) (-446778243/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-28966663469/10000000000) (-2048152481/1000000000) hT hI23 (by norm_num)
  have e3 := icmul (18848179771/5000000000) (38209940227/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8015845071/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (8640818587/5000000000) := iadd (8015845071/10000000000) (8640818587/5000000000) (iadd (-29680514471/10000000000) (-20928303053/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14676562829/10000000000) (581053421/250000000) hT hS23 (by norm_num)
  have f2 := imul_nx (77936331/1250000000) (177934429/2000000000) hM hI23 (by norm_num)
  have f3 := icmul (-972654429/2000000000) (-4412319747/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18199210431/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (27481918337/10000000000) := isub (18199210431/10000000000) (27481918337/10000000000) (isub (3446722671/2500000000) (1413665387/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-178460149/2500000000) (-174460903/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2958161891/10000000000) (-536646141/2000000000) hT hi23 (by norm_num)
  have hY := iadd (-3672002487/10000000000) (-3381074317/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5731000653/2500000000) (23241798041/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (8168187/1000000000) (2839249/312500000) hM hi23 (by norm_num)
  have hYI := isub (5708286661/2500000000) (23160116171/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195969976917/1000000000) (-244842326939/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (19668960571/10000000000) (20766572953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-81391316351/2500000000) (-160515902389/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-109775539/2500000000) (-377329317/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-8150109189/250000000) (-64281826819/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3223687867/10000000000) (3449954397/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (7515287889/2000000000) (41437188261/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-19106750197/5000000000) (-4265810631/1250000000) g3 g4 (by norm_num)
  have hPR2 : (1065650873/1250000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (1795311257/1000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6480697633/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (15941698331/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1065650873/1250000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6480697633/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (73/128) (147/256) (114607/8192) (21923/131072) (1065650873/1250000000) (6480697633/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt230.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt230.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt230.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt230.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6486795133/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3232322901/5000000000) := imul_px (-6486795133/10000000000) (-3232322901/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1826942759/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-180559531/1000000000) := imul_px (-1826942759/10000000000) (-180559531/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3513204867/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1767677099/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1826942759/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-180559531/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp168 rp169 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt231.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt231.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt231.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt231.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-126199347/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-501988597/1000000000) := imul_px (-126199347/250000000) (-501988597/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (873700163/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1773470647/10000000000) := imul_nn (873700163/5000000000) (1773470647/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1534769013/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-371132943/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-79542433/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-32124663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt232.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt232.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt232.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt232.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (480769433/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (969723909/2500000000) := imul_nn (480769433/1250000000) (969723909/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (584523639/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1185113659/5000000000) := imul_nn (584523639/2500000000) (1185113659/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2311386451/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (299295483/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2258552123/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (467620531/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp174 rp175 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-138226937/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3422906073/10000000000) := imul_px (-138226937/400000000) (-3422906073/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-505262063/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1989343601/10000000000) := imul_px (-505262063/2500000000) (-1989343601/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-572143487/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1028542209/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (237503871/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (174379527/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt234.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt234.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt234.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt234.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3566345737/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3592798621/10000000000) := imul_nn (3566345737/10000000000) (3592798621/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-237472009/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-214015703/10000000000) := imul_px (-237472009/10000000000) (-214015703/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2422058763/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (641064103/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (15931/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (134743351/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt235.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt235.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt235.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt235.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1656114879/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-203015511/1250000000) := imul_px (-1656114879/10000000000) (-203015511/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1414258763/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2861410957/10000000000) := imul_nn (1414258763/5000000000) (2861410957/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (191485971/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (235033081/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (707137347/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (749038577/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt236.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt236.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt236.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt236.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1044997659/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2057439709/10000000000) := imul_px (-1044997659/5000000000) (-2057439709/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-448479533/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2209677783/10000000000) := imul_px (-448479533/2000000000) (-2209677783/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-662025717/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-223461477/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (586151723/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (31459061/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp186 rp187 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt237.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt237.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt237.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt237.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1104047479/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (448047417/2000000000) := imul_nn (1104047479/5000000000) (448047417/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-894095677/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-878303787/5000000000) := imul_px (-894095677/5000000000) (-878303787/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (221010881/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11229297/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1202039631/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-970131049/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1847317757/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (469699747/2500000000) := imul_nn (1847317757/10000000000) (469699747/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (190737241/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1938935023/10000000000) := imul_nn (190737241/1000000000) (1938935023/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2731361281/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (187608043/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (705332779/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (484401987/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp192 rp193 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt239.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt239.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt239.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt239.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1370352389/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-167539989/1250000000) := imul_px (-1370352389/10000000000) (-167539989/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2127285171/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (134895887/625000000) := imul_nn (2127285171/10000000000) (134895887/625000000) hp11 hs11 (by norm_num)
  have hS11 : (340252223/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (207676097/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (56652359/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1563569083/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp195 rp196 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt240.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt240.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt240.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt240.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-237269863/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2345397847/10000000000) := imul_px (-237269863/1000000000) (-2345397847/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-32292789/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-491296821/10000000000) := imul_px (-32292789/625000000) (-491296821/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-505844869/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-683989071/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1157966663/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (527168269/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt241.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt241.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt241.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt241.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-560636939/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-535907167/10000000000) := imul_px (-560636939/10000000000) (-535907167/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2251687467/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-556132251/2500000000) := imul_px (-2251687467/10000000000) (-556132251/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1572326677/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-609948119/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (64245859/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (411312341/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt242.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt242.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt242.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt242.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1564485013/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (398669367/2500000000) := imul_nn (1564485013/10000000000) (398669367/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-24355731/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1528621747/10000000000) := imul_px (-24355731/156250000) (-1528621747/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-61263/78125000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (37478123/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-59780837/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-558654703/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt243.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt243.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt243.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt243.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2071428459/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (262151847/1250000000) := imul_nn (2071428459/10000000000) (262151847/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (39222581/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (415665163/10000000000) := imul_nn (39222581/1000000000) (415665163/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (412717359/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1235998003/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-220459023/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-701644243/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt244.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt244.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt244.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt244.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (115643121/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (476068629/5000000000) := imul_nn (115643121/1250000000) (476068629/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (56373471/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1832345201/10000000000) := imul_nn (56373471/312500000) (1832345201/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2988731763/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (214008329/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (701655957/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (565350479/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt245.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt245.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt245.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt245.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-730504607/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-352392313/5000000000) := imul_px (-730504607/10000000000) (-352392313/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1827809759/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1855137943/10000000000) := imul_nn (1827809759/10000000000) (1855137943/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (564556789/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1359674319/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (632366429/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2985838901/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt246.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt246.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt246.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt246.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-443946293/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-874317193/5000000000) := imul_px (-443946293/2500000000) (-874317193/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (731084979/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (37831229/500000000) := imul_nn (731084979/10000000000) (37831229/500000000) hp18 hs18 (by norm_num)
  have hS18 : (1884539/39062500) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (242678563/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (652110139/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3742463481/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp216 rp217 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt247.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt247.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt247.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt247.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-875450501/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1724283463/10000000000) := imul_px (-875450501/5000000000) (-1724283463/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-660610007/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-635430217/10000000000) := imul_px (-660610007/10000000000) (-635430217/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-634229509/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-753569211/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (162496293/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (194189579/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt248.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt248.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt248.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt248.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-217572819/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-844117467/10000000000) := imul_px (-217572819/2500000000) (-844117467/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-39935181/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-785060421/5000000000) := imul_px (-39935181/250000000) (-785060421/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1069375147/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-798843339/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (125316681/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (768456211/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp222 rp223 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt249.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt249.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt249.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt249.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (156961293/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (3357409/100000000) := imul_nn (156961293/5000000000) (3357409/100000000) hp21 hc21 (by norm_num)
  have hi21 : (-1732804009/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1708924177/10000000000) := imul_px (-1732804009/10000000000) (-1708924177/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-456206927/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-630972889/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-730270561/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-34402351/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp225 rp226 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt250.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt250.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt250.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt250.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (125315699/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1280598111/10000000000) := imul_nn (125315699/1000000000) (1280598111/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-577561687/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-225573269/2000000000) := imul_px (-577561687/5000000000) (-225573269/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-285835359/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (18652333/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-377078787/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-12998781/100000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp228 rp229 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt251.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt251.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt251.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt251.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1641012291/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (415805161/2500000000) := imul_nn (1641012291/10000000000) (415805161/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-4863893/250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-21858923/1250000000) := imul_px (-4863893/250000000) (-21858923/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (1069341573/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1681872977/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-415989931/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-368687371/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt252.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt252.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt252.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt252.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1422830379/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (22636829/156250000) := imul_nn (1422830379/10000000000) (22636829/156250000) hp24 hc24 (by norm_num)
  have hi24 : (743153741/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (767899573/10000000000) := imul_nn (743153741/10000000000) (767899573/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (155760747/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3130630033/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-668397957/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-706849911/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1345192593/10000000000) (-132640011/1250000000) hM hS24 (by norm_num)
  have e2 := imul_px (-18706330909/10000000000) (-9888909637/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (4268491137/1250000000) (67910487/19531250) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (7048202797/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (23820139619/10000000000) := iadd (7048202797/5000000000) (23820139619/10000000000) (iadd (-10025761751/5000000000) (-438001189/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34865765491/10000000000) (8761636797/2000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (150481719/5000000000) (114880899/2000000000) hM hI24 (by norm_num)
  have f3 := icmul (2229461223/1250000000) (2303698719/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3965442811/2500000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (25671530763/10000000000) := isub (3965442811/2500000000) (25671530763/10000000000) (isub (8572840249/2500000000) (43507220547/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-311256399/5000000000) (-605814497/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1299600537/1250000000) (1343191523/1250000000) hT hi24 (by norm_num)
  have hY := iadd (4887145749/5000000000) (10139717687/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2488194599/1250000000) (2534131109/1250000000) hT hr24 (by norm_num)
  have v2 := imul_py (-20622303/625000000) (-4944077/156250000) hM hi24 (by norm_num)
  have hYI := isub (505549443/250000000) (515075143/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392124415517/2000000000) (-489915176667/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4918398857/2500000000) (10385732651/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-142023253453/5000000000) (-278826478597/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (365512651/2500000000) (797519967/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-141292228151/5000000000) (-277231438663/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2799218923/10000000000) (752320173/2500000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-7527804281/500000000) (-5825316741/400000000) hw hi24 (by norm_num)
  have hZI := isub (18554017181/1250000000) (19195670789/1250000000) g3 g4 (by norm_num)
  have hPR2 : (8045350721/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (4492596177/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24302631/40000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (16093754981/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8045350721/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (24302631/40000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (73/128) (147/256) (57317/4096) (684713/4194304) (8045350721/10000000000) (24302631/40000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp255 rp256 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt164.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt164.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt164.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt164.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-809114627/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3225277253/5000000000) := imul_px (-809114627/1250000000) (-3225277253/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-56559491/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-357515831/2000000000) := imul_px (-56559491/312500000) (-357515831/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (440885373/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1774722747/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-56559491/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-357515831/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp257 rp258 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt167.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt167.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt167.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt167.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2510357741/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4991989431/10000000000) := imul_px (-2510357741/5000000000) (-4991989431/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1755998057/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (446010701/2500000000) := imul_nn (1755998057/10000000000) (446010701/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-746816249/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1442543937/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-10781131/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3536351/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp259 rp260 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3837079733/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3869024589/10000000000) := imul_nn (3837079733/10000000000) (3869024589/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1153594211/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (584533041/2500000000) := imul_nn (1153594211/5000000000) (584533041/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (468689447/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (606620163/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2253282767/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2334595813/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp261 rp262 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt173.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt173.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt173.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt173.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3444519539/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3412256681/10000000000) := imul_px (-3444519539/10000000000) (-3412256681/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-497434703/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-24484343/125000000) := imul_px (-497434703/2500000000) (-24484343/125000000) hp5 hs5 (by norm_num)
  have hS5 : (-68817019/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-985776029/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (52708791/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (375848373/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp263 rp264 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt176.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt176.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt176.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt176.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3540050639/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (891603283/2500000000) := imul_nn (3540050639/10000000000) (891603283/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-256541589/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-58360887/2500000000) := imul_px (-256541589/10000000000) (-58360887/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (487795667/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2580637103/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3501183/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5696193/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp265 rp266 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt179.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt179.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt179.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt179.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-203174913/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-199261303/1250000000) := imul_px (-203174913/1250000000) (-199261303/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (563500497/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (142494447/500000000) := imul_nn (563500497/2000000000) (142494447/500000000) hp7 hs7 (by norm_num)
  have hS7 : (813579031/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (986546679/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2824504851/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (598458753/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp267 rp268 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt182.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt182.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt182.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt182.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2088184189/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1027894663/5000000000) := imul_px (-2088184189/10000000000) (-1027894663/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-442035627/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-136103511/625000000) := imul_px (-442035627/2000000000) (-136103511/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-637302579/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1069242647/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (153581679/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (814637589/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp269 rp270 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt185.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt185.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt185.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt185.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (544082599/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2208127239/10000000000) := imul_nn (544082599/2500000000) (2208127239/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-894492939/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-109857817/625000000) := imul_px (-894492939/5000000000) (-109857817/625000000) hp9 hs9 (by norm_num)
  have hS9 : (450862619/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71180287/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-587329581/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-943087483/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp271 rp272 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt188.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt188.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt188.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt188.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1844265811/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1876307801/10000000000) := imul_nn (1844265811/10000000000) (1876307801/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (938162537/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (954198323/5000000000) := imul_nn (938162537/5000000000) (954198323/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2745991049/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3015192393/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (87708239/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (965309163/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp273 rp274 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt191.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt191.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt191.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt191.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1340743883/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-655702677/5000000000) := imul_px (-1340743883/10000000000) (-655702677/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (26475019/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2148511011/10000000000) := imul_nn (26475019/125000000) (2148511011/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (702623583/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1703787039/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (352458429/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1556910087/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp275 rp276 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt194.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt194.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt194.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt194.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2353493427/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2326682821/10000000000) := imul_px (-2353493427/10000000000) (-2326682821/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-61637641/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-468607461/10000000000) := imul_px (-61637641/1250000000) (-468607461/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-948246261/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-311447891/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (72705197/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2645212713/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp277 rp278 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt197.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt197.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt197.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt197.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-11471023/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-274404589/5000000000) := imul_px (-11471023/200000000) (-274404589/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2224728823/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2197700503/10000000000) := imul_px (-2224728823/10000000000) (-2197700503/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1521797411/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1830789/15625000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (101837481/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (44751221/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp279 rp280 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt200.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt200.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt200.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt200.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (191887441/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1564686223/10000000000) := imul_nn (191887441/1250000000) (1564686223/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-778164959/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-763377883/5000000000) := imul_px (-778164959/5000000000) (-763377883/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (13302117/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (392981263/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1454492437/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-269810889/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp281 rp282 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt203.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt203.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt203.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt203.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2053281047/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1039366779/5000000000) := imul_nn (2053281047/10000000000) (1039366779/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (23052063/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (196129177/5000000000) := imul_nn (23052063/625000000) (196129177/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (516645791/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2471714821/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1085659429/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-343492601/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp283 rp284 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt206.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt206.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt206.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt206.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (931526301/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (479413283/5000000000) := imul_nn (931526301/10000000000) (479413283/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (71026671/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (36081567/200000000) := imul_nn (71026671/400000000) (36081567/200000000) hp16 hs16 (by norm_num)
  have hS16 : (599621893/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3430541387/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (345003673/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (279273287/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt209.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt209.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt209.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt209.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-705364037/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-68027523/1000000000) := imul_px (-705364037/10000000000) (-68027523/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (1814285871/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1841136901/10000000000) := imul_nn (1814285871/10000000000) (1841136901/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (573186357/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2750266157/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2504293217/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2958230049/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp287 rp288 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt212.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt212.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt212.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt212.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-874520267/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-430503857/2500000000) := imul_px (-874520267/5000000000) (-430503857/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (369418483/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (95554603/1250000000) := imul_nn (369418483/5000000000) (95554603/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (271852447/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1028250729/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3243130183/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3722666873/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp289 rp290 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt215.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt215.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt215.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt215.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-868333081/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1710513381/10000000000) := imul_px (-868333081/5000000000) (-1710513381/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-636941193/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-612351177/10000000000) := imul_px (-636941193/10000000000) (-612351177/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-298240317/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-170565663/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (260618899/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (194394731/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp291 rp292 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt218.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt218.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt218.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt218.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-437644913/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-424831569/5000000000) := imul_px (-437644913/5000000000) (-424831569/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-314082223/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1543571737/10000000000) := imul_px (-314082223/2000000000) (-1543571737/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1034125547/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-153192579/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (8286223/80000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1566743959/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp293 rp294 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt221.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt221.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt221.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt221.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (293868507/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (157434681/5000000000) := imul_nn (293868507/10000000000) (157434681/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1715266783/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1691878033/10000000000) := imul_px (-1715266783/10000000000) (-1691878033/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1774382587/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-304264107/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-169872227/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-62567037/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp295 rp296 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt224.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt224.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt224.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt224.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (245409131/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (39192339/312500000) := imul_nn (245409131/2000000000) (39192339/312500000) hp22 hc22 (by norm_num)
  have hi22 : (-576722123/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1126482609/10000000000) := imul_px (-576722123/5000000000) (-1126482609/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-136834233/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (1854921/500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-916466577/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1251616683/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp297 rp298 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt227.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt227.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt227.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt227.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (64760821/400000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1641077651/10000000000) := imul_nn (64760821/400000000) (1641077651/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-208872539/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-189504671/10000000000) := imul_px (-208872539/10000000000) (-189504671/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (1071683593/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1678176071/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2041805693/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-720560677/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-357267953/5000000000) (-90423303/2000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-571301819/200000000) (-20156699797/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (1489498883/400000000) (37744785973/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (7957845219/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (17135969661/10000000000) := iadd (7957845219/10000000000) (17135969661/10000000000) (iadd (-3659953357/1250000000) (-2576102039/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (749472083/500000000) (23477871701/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (607973071/10000000000) (869362581/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-4804068397/10000000000) (-4358607433/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (1154917907/625000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (27673967027/10000000000) := isub (1154917907/625000000) (27673967027/10000000000) (isub (14120079079/10000000000) (2286989863/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-349370047/5000000000) (-683024283/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1461075139/5000000000) (-2650567041/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-905222593/2500000000) (-833397831/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22644942841/10000000000) (22958860639/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (79947283/10000000000) (88934011/10000000000) hM hi23 (by norm_num)
  have hYI := isub (2255600883/1000000000) (5719728339/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195969397083/1000000000) (-489683204293/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (20761680603/10000000000) (21859550477/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-321600997833/10000000000) (-317122863399/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-456585981/10000000000) (-78688709/2000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-161028791907/5000000000) (-620149037/19531250) g1 g2 (by norm_num)
  have g3 := imul_nn (1680679351/5000000000) (143492879/400000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (37118901809/10000000000) (319786137/78125000) hw hi23 (by norm_num)
  have hZI := isub (-18785633417/5000000000) (-16765789917/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8457765577/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (8897996723/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1380620411/2000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (16274471381/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8457765577/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1380620411/2000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (147/256) (37/64) (114607/8192) (2771983/16777216) (8457765577/10000000000) (1380620411/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (147/256) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-109/256) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11268417/16777216) := rpow_mid 2 (by norm_num) rp255 rp256 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt230.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt230.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt230.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt230.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1617313769/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-128943317/200000000) := imul_px (-1617313769/2500000000) (-128943317/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-1822002773/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-900356553/5000000000) := imul_px (-1822002773/10000000000) (-900356553/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (882686231/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (71056683/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1822002773/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-900356553/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4463937/8388608) := rpow_mid 3 (by norm_num) rp257 rp258 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt231.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt231.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt231.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt231.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5026357087/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4998389207/10000000000) := imul_px (-5026357087/10000000000) (-4998389207/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (869958699/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (353175233/2000000000) := imul_nn (869958699/5000000000) (353175233/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1495612163/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1445555057/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-656683/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-34836941/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (473027/1048576) := rpow_mid 4 (by norm_num) rp259 rp260 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt232.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt232.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt232.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt232.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3825383941/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3857947281/10000000000) := imul_nn (3825383941/10000000000) (3857947281/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2325467457/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1178713337/5000000000) := imul_nn (2325467457/10000000000) (1178713337/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1164885889/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (75387257/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1121691041/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2322589733/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (416139/1048576) := rpow_mid 5 (by norm_num) rp261 rp262 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt233.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt233.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt233.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt233.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3434016331/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3401454237/10000000000) := imul_px (-3434016331/10000000000) (-3401454237/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-502095529/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1976876103/10000000000) := imul_px (-502095529/2500000000) (-1976876103/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1104244553/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-989062013/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (117499983/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (34571363/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2998203/8388608) := rpow_mid 6 (by norm_num) rp263 rp264 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt234.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt234.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt234.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt234.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (885367901/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3567739861/10000000000) := imul_nn (885367901/2500000000) (3567739861/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-235815709/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-212523011/10000000000) := imul_px (-235815709/10000000000) (-212523011/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2437227051/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (322334731/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-815743/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (133190619/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (686055/2097152) := rpow_mid 7 (by norm_num) rp265 rp266 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt235.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt235.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt235.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt235.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1643574049/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-402956439/2500000000) := imul_px (-1643574049/10000000000) (-402956439/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1403549591/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (567948619/2000000000) := imul_nn (1403549591/5000000000) (567948619/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (396826501/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (241713023/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2806283439/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1486466857/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5083337/16777216) := rpow_mid 8 (by norm_num) rp267 rp268 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt236.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt236.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt236.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt236.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2073087501/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-408159017/2000000000) := imul_px (-2073087501/10000000000) (-408159017/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-222425693/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1095900779/5000000000) := imul_px (-222425693/1000000000) (-1095900779/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1279434499/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1073942993/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (582026509/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (195283039/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4750903/16777216) := rpow_mid 9 (by norm_num) rp269 rp270 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt237.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt237.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt237.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt237.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (437844839/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2221091641/10000000000) := imul_nn (437844839/2000000000) (2221091641/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-177290917/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-17415953/100000000) := imul_px (-177290917/1000000000) (-17415953/100000000) hp9 hs9 (by norm_num)
  have hS9 : (1776933/19531250) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (143393581/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1190882661/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-120057893/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1117999/4194304) := rpow_mid 10 (by norm_num) rp271 rp272 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (915388273/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (930988117/5000000000) := imul_nn (915388273/5000000000) (930988117/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1890293459/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1921573811/10000000000) := imul_nn (1890293459/10000000000) (1921573811/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1370283121/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1504562441/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (349705399/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (961110667/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4233825/16777216) := rpow_mid 11 (by norm_num) rp273 rp274 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt239.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt239.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt239.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt239.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-678788203/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1327824079/10000000000) := imul_px (-678788203/5000000000) (-1327824079/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2107452443/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (534552937/2500000000) := imul_nn (2107452443/10000000000) (534552937/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (345747459/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1681300803/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2806863241/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (619864483/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2013743/8388608) := rpow_mid 12 (by norm_num) rp275 rp276 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt240.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt240.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt240.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt240.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2349778943/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2322742157/10000000000) := imul_px (-2349778943/10000000000) (-2322742157/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-255846789/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-15204721/312500000) := imul_px (-255846789/5000000000) (-15204721/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-966789107/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-320720677/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2295169663/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2612771343/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (961641/4194304) := rpow_mid 13 (by norm_num) rp277 rp278 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt241.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt241.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt241.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt241.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-277523869/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-530564617/10000000000) := imul_px (-277523869/5000000000) (-530564617/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1114619773/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-275294037/1250000000) := imul_px (-1114619773/5000000000) (-275294037/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-304367369/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1172005971/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (65930117/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (410419047/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3686311/16777216) := rpow_mid 14 (by norm_num) rp279 rp280 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt242.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt242.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt242.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt242.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (774219987/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1578322697/10000000000) := imul_nn (774219987/5000000000) (1578322697/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-385695077/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-302588903/2000000000) := imul_px (-385695077/2500000000) (-302588903/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (26603129/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (203158363/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1476850191/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-275631367/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1771563/8388608) := rpow_mid 15 (by norm_num) rp281 rp282 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt243.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt243.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt243.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt243.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (512407889/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1037573423/5000000000) := imul_nn (512407889/2500000000) (1037573423/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (388098557/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (411291329/10000000000) := imul_nn (388098557/10000000000) (411291329/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (415246937/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (620365893/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-544375817/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-691234139/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3414223/16777216) := rpow_mid 16 (by norm_num) rp283 rp284 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt244.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt244.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt244.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt244.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (457589783/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (470940349/5000000000) := imul_nn (457589783/5000000000) (470940349/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (223064927/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (906303457/5000000000) := imul_nn (223064927/1250000000) (906303457/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2991414251/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (342334427/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (347883891/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (44854911/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3297413/16777216) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt245.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt245.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt245.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt245.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-722464499/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-697027611/10000000000) := imul_px (-722464499/10000000000) (-697027611/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (903846241/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (458679963/2500000000) := imul_nn (903846241/5000000000) (458679963/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (283618719/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2726316659/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (312932533/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2956092627/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (99717/524288) := rpow_mid 18 (by norm_num) rp287 rp288 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt246.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt246.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt246.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt246.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1755848159/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-432250709/2500000000) := imul_px (-1755848159/10000000000) (-432250709/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (361438621/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (9351623/125000000) := imul_nn (361438621/5000000000) (9351623/125000000) hp18 hs18 (by norm_num)
  have hS18 : (513101593/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (997313823/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1613168753/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3704222467/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3093399/16777216) := rpow_mid 19 (by norm_num) rp289 rp290 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt247.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt247.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt247.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt247.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1730877893/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-213070643/1250000000) := imul_px (-1730877893/10000000000) (-213070643/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-40815959/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-628163653/10000000000) := imul_px (-40815959/625000000) (-628163653/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-12177763/100000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-707251321/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1286641081/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1538029407/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (93863/524288) := rpow_mid 20 (by norm_num) rp291 rp292 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt248.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt248.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt248.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt248.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-860166419/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-104287161/1250000000) := imul_px (-860166419/10000000000) (-104287161/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1578823209/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-193981823/1250000000) := imul_px (-1578823209/10000000000) (-193981823/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2077942719/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1541548609/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (994458953/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (152420423/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1460317/8388608) := rpow_mid 21 (by norm_num) rp293 rp294 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt249.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt249.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt249.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt249.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (155105679/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (331771637/10000000000) := imul_nn (155105679/5000000000) (331771637/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-428079527/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-337744217/2000000000) := imul_px (-428079527/2500000000) (-337744217/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1767731361/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-302444243/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-143571831/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-32903371/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2843649/16777216) := rpow_mid 22 (by norm_num) rp295 rp296 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt250.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt250.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt250.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt250.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (619058391/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (253045681/2000000000) := imul_nn (619058391/5000000000) (253045681/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1141259613/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-557164929/5000000000) := imul_px (-1141259613/10000000000) (-557164929/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-529614579/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (55451433/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-116194923/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1278846713/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2771983/16777216) := rpow_mid 23 (by norm_num) rp297 rp298 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt251.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt251.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt251.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt251.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1621035827/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1642973187/10000000000) := imul_nn (1621035827/10000000000) (1642973187/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-48046817/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-172742629/10000000000) := imul_px (-48046817/2500000000) (-172742629/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (17053457/156250000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (84921231/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-512826509/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-725794671/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-361578679/5000000000) (-460443339/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3588095339/1250000000) (-10153948957/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (37283824021/10000000000) (37788383301/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (7855903951/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (265938157/156250000) := iadd (7855903951/10000000000) (265938157/156250000) (iadd (-2942792007/1000000000) (-20768341253/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15269105831/10000000000) (2376674901/1000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (612389253/10000000000) (873407649/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1105076791/2500000000) (-3973080467/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18368778649/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (27574666921/10000000000) := isub (18368778649/10000000000) (27574666921/10000000000) (isub (7197849091/5000000000) (23154359757/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (147/256) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (19/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-349773589/5000000000) (-683874489/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2689354893/10000000000) (-2416688779/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-3388902071/10000000000) (-775140817/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22678473269/10000000000) (22990794473/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (18218949/2500000000) (10228717/1250000000) hM hi23 (by norm_num)
  have hYI := isub (22596643533/10000000000) (22917918677/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-615386963/2500000000) (-2422485351/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392123255849/2000000000) (-244956863541/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2595821619/1250000000) (10932350159/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-4026549971/125000000) (-63533416299/2000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-210105851/5000000000) (-8968181/250000000) hwi hi23 (by norm_num)
  have hZ := iadd (-161272104691/5000000000) (-63605161747/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (26930687/80000000) (3592311637/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (33851594079/10000000000) (37680548631/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-8578553189/2500000000) (-15129641221/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1647509429/2000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (8781112831/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1696373113/2500000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (8083355037/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1647509429/2000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1696373113/2500000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (147/256) (37/64) (57317/4096) (2771983/16777216) (1647509429/2000000000) (1696373113/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6482185949/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-258413931/400000000) := imul_px (-6482185949/10000000000) (-258413931/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-921081747/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1821982003/10000000000) := imul_px (-921081747/5000000000) (-1821982003/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3517814051/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (141586069/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-921081747/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1821982003/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp168 rp169 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2527103769/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5025627111/10000000000) := imul_px (-2527103769/5000000000) (-5025627111/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (432361793/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (878497271/5000000000) := imul_nn (432361793/2500000000) (878497271/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1536393487/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-742987693/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-56358161/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-64987461/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (959043231/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1934056313/5000000000) := imul_nn (959043231/2500000000) (1934056313/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2355697193/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (596631041/2500000000) := imul_nn (2355697193/10000000000) (596631041/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2299779437/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (59553431/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2242980871/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2321536703/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp174 rp175 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-86125169/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1705967143/5000000000) := imul_px (-86125169/250000000) (-1705967143/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1019874693/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2007530623/10000000000) := imul_px (-1019874693/5000000000) (-2007530623/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1145227323/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-514898523/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40646297/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (981269/31250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3567656393/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1797004579/5000000000) := imul_nn (3567656393/10000000000) (1797004579/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2165891/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-38588833/2000000000) := imul_px (-2165891/100000000) (-38588833/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (242242907/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (160263257/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2671523/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (24212383/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1675518579/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1643538627/10000000000) := imul_px (-1675518579/10000000000) (-1643538627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2817240019/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2850133157/10000000000) := imul_nn (2817240019/10000000000) (2850133157/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (746910491/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (184134697/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (700970601/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (46424923/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-518669867/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-408445081/2000000000) := imul_px (-518669867/2500000000) (-408445081/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1128244511/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-444766553/2000000000) := imul_px (-1128244511/5000000000) (-444766553/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1327768977/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14019399/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (273696691/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (747362307/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp186 rp187 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1110438303/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2253298303/10000000000) := imul_nn (1110438303/5000000000) (2253298303/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1772015697/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-435027437/2500000000) := imul_px (-1772015697/10000000000) (-435027437/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (893107629/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1131746383/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-244924463/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-992747441/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (14655277/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (372809447/2000000000) := imul_nn (14655277/80000000) (372809447/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (480384121/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1953764119/10000000000) := imul_nn (480384121/2500000000) (1953764119/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1362508627/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1497896809/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (696914169/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (480508339/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp192 rp193 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1387280449/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-339197673/2500000000) := imul_px (-1387280449/10000000000) (-339197673/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2116489887/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (85912937/400000000) := imul_nn (2116489887/10000000000) (85912937/400000000) hp11 hs11 (by norm_num)
  have hS11 : (267547361/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (819501463/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (351675507/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3108840103/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp195 rp196 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2368440769/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1170564213/5000000000) := imul_px (-2368440769/10000000000) (-1170564213/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-268031787/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-127760987/2500000000) := imul_px (-268031787/5000000000) (-127760987/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-257675991/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1404251/20000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1138670241/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (519559231/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-542310277/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-258521927/5000000000) := imul_px (-542310277/10000000000) (-258521927/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2256184353/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-69655553/312500000) := imul_px (-2256184353/10000000000) (-69655553/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-1573014241/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-609584677/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21156129/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (368818459/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (39446133/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (402082383/2500000000) := imul_nn (39446133/250000000) (402082383/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-96559927/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-757273427/5000000000) := imul_px (-96559927/625000000) (-757273427/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (4831079/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (194580089/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1523802703/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-229145679/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2067784451/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (523399907/2500000000) := imul_nn (2067784451/10000000000) (523399907/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (20534689/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (21690063/500000000) := imul_nn (20534689/500000000) (21690063/500000000) hp15 hs15 (by norm_num)
  have hS15 : (207261553/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1241379903/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1113108923/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-142385427/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (454106503/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (935255271/10000000000) := imul_nn (454106503/5000000000) (935255271/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (90628627/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (368196313/2000000000) := imul_nn (90628627/500000000) (368196313/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (372603567/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3418015077/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (699463617/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (112905443/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-29909197/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-721665319/10000000000) := imul_px (-29909197/400000000) (-721665319/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (910492153/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (462122801/2500000000) := imul_nn (910492153/5000000000) (462122801/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2233098611/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1348174879/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2520447923/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1488772817/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1782962857/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-438953729/2500000000) := imul_px (-1782962857/10000000000) (-438953729/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (71380279/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (184854989/2500000000) := imul_nn (71380279/1000000000) (184854989/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (225067877/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (470267421/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3234250713/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (371696559/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp216 rp217 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-872249773/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-68714593/400000000) := imul_px (-872249773/5000000000) (-68714593/400000000) hp19 hc19 (by norm_num)
  have hi19 : (-338752857/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-326203883/5000000000) := imul_px (-338752857/5000000000) (-326203883/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-80897737/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-777329983/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2556744999/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (11970929/39062500) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-854087561/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-827754311/10000000000) := imul_px (-854087561/10000000000) (-827754311/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-200768749/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-789394427/5000000000) := imul_px (-200768749/1250000000) (-789394427/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2148451353/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-802542147/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (950595007/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (148576897/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp222 rp223 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (82936353/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (70634193/2000000000) := imul_nn (82936353/2500000000) (70634193/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-216174831/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-852745047/5000000000) := imul_px (-216174831/1250000000) (-852745047/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1816705941/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1251913329/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-778803641/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-54930281/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp225 rp226 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (316217103/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1292160511/10000000000) := imul_nn (316217103/2500000000) (1292160511/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-285492739/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1114919179/10000000000) := imul_px (-285492739/2500000000) (-1114919179/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-551837529/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (20123591/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1920774597/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1334640303/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp228 rp229 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (102680161/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (332992387/2000000000) := imul_nn (102680161/625000000) (332992387/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-7105787/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-19735513/1250000000) := imul_px (-7105787/400000000) (-19735513/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (1091045047/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1705209117/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-262302409/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1492524407/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (707483611/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1440977309/10000000000) := imul_nn (707483611/5000000000) (1440977309/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (378882301/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (1528619/19531250) := imul_nn (378882301/5000000000) (1528619/19531250) hp24 hs24 (by norm_num)
  have hS24 : (2506012269/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1573093213/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-134065467/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-709871479/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2675825/16777216) := rpow_mid 25 (by norm_num) rp299 rp300 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (94287623/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (779066561/10000000000) := imul_nn (94287623/1250000000) (779066561/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1374308253/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (350031517/2500000000) := imul_nn (1374308253/10000000000) (350031517/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3260313253/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3925252987/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (33653583/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (690254589/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1686632143/10000000000) (-347045063/2500000000) hM hS25 (by norm_num)
  have e2 := imul_nn (117732081/2500000000) (9661289237/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (94287623/50000000) (779066561/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (17641820781/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (2774977301/1000000000) := iadd (17641820781/10000000000) (2774977301/1000000000) (iadd (-1215703819/10000000000) (1654621797/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45622894219/10000000000) (54940604583/10000000000) hT hS25 (by norm_num)
  have f2 := imul_py (-296593769/10000000000) (-1791133/1250000000) hM hI25 (by norm_num)
  have f3 := icmul (1374308253/400000000) (350031517/100000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (10634071583/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (20879492027/10000000000) := isub (10634071583/10000000000) (20879492027/10000000000) (isub (45637223283/10000000000) (3452324897/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-334755163/10000000000) (-64233443/2000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (19231256381/10000000000) (19597150279/10000000000) hT hi25 (by norm_num)
  have hY := iadd (9448250609/5000000000) (2409497883/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10555241577/10000000000) (1090436413/1000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-60161667/1000000000) (-117030937/2000000000) hM hi25 (by norm_num)
  have hYI := isub (5570198131/5000000000) (3595619/3125000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961544603259/10000000000) (-1960583015083/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3935646057/2000000000) (20776357651/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-152817380831/10000000000) (-147886969749/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (676098857/2500000000) (581790399/2000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-150112985403/10000000000) (-72489008877/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (742165423/5000000000) (1618616551/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-274640973257/10000000000) (-33680567729/1250000000) hw hi25 (by norm_num)
  have hZI := isub (135464436339/5000000000) (17266224363/625000000) g3 g4 (by norm_num)
  have hPR2 : (750345263/1000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (8909131171/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (231367097/400000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (4057539799/2500000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (750345263/1000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (231367097/400000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (73/128) (147/256) (114661/8192) (2675825/16777216) (750345263/1000000000) (231367097/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (147/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-109/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2817103/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6477995773/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6455553839/10000000000) := imul_px (-6477995773/10000000000) (-6455553839/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-929492947/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-229593623/1250000000) := imul_px (-929492947/5000000000) (-229593623/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3522004227/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3544446161/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-929492947/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-229593623/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8927869/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp168 rp169 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5060835087/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-629067671/1250000000) := imul_px (-5060835087/10000000000) (-629067671/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1710121639/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1736918081/10000000000) := imul_nn (1710121639/10000000000) (1736918081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-76941543/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1488095207/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-29772851/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-99830903/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7568427/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp171 rp172 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1912752153/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (964466957/2500000000) := imul_nn (1912752153/5000000000) (964466957/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1186129533/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2403774123/10000000000) := imul_nn (1186129533/5000000000) (2403774123/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1143336723/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2369772621/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2223394811/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (115197161/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6658219/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp174 rp175 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-429400371/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-212618441/625000000) := imul_px (-429400371/1250000000) (-212618441/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-128541253/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2024053161/10000000000) := imul_px (-128541253/625000000) (-2024053161/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-574264761/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-206424487/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (166734763/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (279890059/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5996401/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3568846469/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (449386797/1250000000) := imul_nn (3568846469/10000000000) (449386797/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-97849433/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-171865899/10000000000) := imul_px (-97849433/5000000000) (-171865899/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2420316947/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2562971941/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-28964103/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (675151/62500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5488435/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-169331767/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-25963209/156250000) := imul_px (-169331767/1000000000) (-25963209/156250000) hp7 hc7 (by norm_num)
  have hi7 : (1403369457/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2839452713/10000000000) := imul_nn (1403369457/5000000000) (2839452713/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (726999277/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (180265313/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2777774811/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2947476873/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1270833/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-82370561/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-405383659/2000000000) := imul_px (-82370561/400000000) (-405383659/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1135236753/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2237885253/10000000000) := imul_px (-1135236753/5000000000) (-2237885253/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-333066187/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-112559173/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (101460261/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (35479581/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2375449/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp186 rp187 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2233540111/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (566559403/2500000000) := imul_nn (2233540111/10000000000) (566559403/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-351149851/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1723514331/10000000000) := imul_px (-351149851/2000000000) (-1723514331/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (901275363/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (570322941/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-24968959/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1013922711/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4471991/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (908970613/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (115595799/625000000) := imul_nn (908970613/5000000000) (115595799/625000000) hp10 hc10 (by norm_num)
  have hi10 : (967630819/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (393400513/2000000000) := imul_nn (967630819/5000000000) (393400513/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2719216589/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1495089333/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (85851711/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (476539927/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1058455/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp192 rp193 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1405064011/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1374309083/10000000000) := imul_px (-1405064011/10000000000) (-1374309083/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (420989069/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (534111237/2500000000) := imul_nn (420989069/2000000000) (534111237/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (657076289/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1615869583/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2791759033/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1544762401/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4027481/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp195 rp196 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt88.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2364014851/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-233670249/1000000000) := imul_px (-2364014851/10000000000) (-233670249/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-555404301/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-10615143/200000000) := imul_px (-555404301/10000000000) (-10615143/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-1049862273/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-720832907/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (559088683/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (639691913/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3846559/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp198 rp199 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt89.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt89.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt89.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt89.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-522279627/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-124403037/2500000000) := imul_px (-522279627/10000000000) (-124403037/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1130318479/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-89346447/400000000) := imul_px (-1130318479/5000000000) (-89346447/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-15721419/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-243689011/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-12141113/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (325106477/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1843153/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp201 rp202 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (397649067/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (810431469/5000000000) := imul_nn (397649067/2500000000) (810431469/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1531552477/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-30028017/200000000) := imul_px (-1531552477/10000000000) (-30028017/200000000) hp14 hs14 (by norm_num)
  have hS14 : (576699/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (402417883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1555834703/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1176294373/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3543121/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp204 rp205 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt91.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2063871057/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1044965579/5000000000) := imul_nn (2063871057/10000000000) (1044965579/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (428602619/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (45243637/1000000000) := imul_nn (428602619/10000000000) (45243637/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (83293017/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2492349041/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-281808021/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-723858003/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1707109/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp207 rp208 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt92.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (445512097/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (459236499/5000000000) := imul_nn (445512097/5000000000) (459236499/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (910475519/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1849546531/10000000000) := imul_nn (910475519/5000000000) (1849546531/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2973349619/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3410822039/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (346859477/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (70355533/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (25761/131072) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt93.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-95711369/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-147893549/2000000000) := imul_px (-95711369/1250000000) (-147893549/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (14169293/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (184128363/1000000000) := imul_nn (14169293/78125000) (184128363/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2207658667/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1335677147/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1253694229/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1483486079/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3190939/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt94.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt94.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt94.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt94.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1789549459/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-352511217/2000000000) := imul_px (-1789549459/10000000000) (-352511217/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (43593841/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (361414361/5000000000) := imul_nn (43593841/625000000) (361414361/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (52263651/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (908798209/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1602444957/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (46122511/125000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1546697/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp216 rp217 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt95.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt95.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt95.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt95.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1737928993/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-26738829/156250000) := imul_px (-1737928993/10000000000) (-26738829/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-694335953/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-133864791/2000000000) := imul_px (-694335953/10000000000) (-133864791/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-263963957/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-802486847/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2510553961/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (120819077/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3003611/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp219 rp220 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt96.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt96.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt96.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt96.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-83827401/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-812384671/10000000000) := imul_px (-83827401/1000000000) (-812384671/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-161416263/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1587046277/10000000000) := imul_px (-161416263/1000000000) (-1587046277/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-431618759/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-807435759/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (896391331/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (179178831/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2920629/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp222 rp223 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt97.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt97.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt97.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt97.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (69610417/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (370378513/10000000000) := imul_nn (69610417/2000000000) (370378513/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-863057627/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1701922217/10000000000) := imul_px (-863057627/5000000000) (-1701922217/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-181004171/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-248898601/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-829723923/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-268491569/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (710911/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp225 rp226 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt98.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt98.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt98.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt98.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1276444043/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (651794941/5000000000) := imul_nn (1276444043/10000000000) (651794941/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-141087269/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-550927541/5000000000) := imul_px (-141087269/1250000000) (-550927541/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-533597667/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (59096877/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-78336883/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1370346651/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1385989/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp228 rp229 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt99.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt99.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt99.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt99.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (411166201/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (333318083/2000000000) := imul_nn (411166201/2500000000) (333318083/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-79926517/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-35031201/2500000000) := imul_px (-79926517/5000000000) (-35031201/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (1111067137/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (431421823/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2118275109/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-302094291/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (84533/524288) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt100.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt100.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt100.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt100.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1406556643/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (716339043/5000000000) := imul_nn (1406556643/10000000000) (716339043/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (77296273/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (399021879/5000000000) := imul_nn (77296273/1000000000) (399021879/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (125881189/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1579182689/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1345312379/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-712427697/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2642385/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2675825/16777216) := rpow_mid 25 (by norm_num) rp299 rp300 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt101.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt101.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt101.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt101.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (739591179/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (381942149/5000000000) := imul_nn (739591179/10000000000) (381942149/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (13825937/100000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1408149643/10000000000) := imul_nn (13825937/100000000) (1408149643/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3257214959/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (980562419/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (37281321/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (347860973/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (645885/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (654159/4194304) := rpow_mid 26 (by norm_num) rp301 rp302 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt102.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt102.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt102.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt102.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-46970397/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-15120697/2000000000) := imul_px (-46970397/5000000000) (-15120697/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (76855701/500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (77888999/500000000) := imul_nn (76855701/500000000) (77888999/500000000) hp26 hs26 (by norm_num)
  have hS26 : (632654833/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3846646191/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1574395341/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1126750963/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-826427893/5000000000) (-336715707/2500000000) hM hS26 (by norm_num)
  have e2 := imul_nn (11018172863/5000000000) (7887256741/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (-610615161/2500000000) (-196569061/1000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (1121314331/625000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (14118236763/5000000000) := iadd (1121314331/625000000) (14118236763/5000000000) (iadd (1019174497/500000000) (3775270517/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (44275412479/10000000000) (26926523337/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-968301609/10000000000) (-41896751/625000000) hM hI26 (by norm_num)
  have f3 := icmul (999124113/250000000) (1012556987/250000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (888696203/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (14856383763/10000000000) := isub (888696203/2000000000) (14856383763/10000000000) (isub (8989152099/2000000000) (54821348283/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (147/256) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (16095273/5000000000) (8073037/2000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (5378632527/2500000000) (545222993/250000000) hT hi26 (by norm_num)
  have hY := iadd (10773360327/5000000000) (4369856981/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-328792779/2500000000) (-132274951/1250000000) hT hr26 (by norm_num)
  have v2 := imul_py (-334679293/5000000000) (-81809291/1250000000) hM hi26 (by norm_num)
  have hYI := isub (-165174197/2500000000) (-194420511/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-154209137/625000000) (-2428283691/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122654209137/625000000) (-1961505540757/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9841432571/5000000000) (133/64) hT h2s (by norm_num)
  have g1 := imul_nx (231713523/156250000) (18435574071/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (756370199/2500000000) (3237261521/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (4463786567/2500000000) (2709104449/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-195220713/10000000000) (-148809319/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-305709234331/10000000000) (-3015057667/100000000) hw hi26 (by norm_num)
  have hZI := isub (301310545987/10000000000) (76390106253/2500000000) g3 g4 (by norm_num)
  have hPR2 : (56588919/80000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (2191572177/1250000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1120728091/2000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (8083046247/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (56588919/80000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1120728091/2000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (73/128) (147/256) (14) (654159/4194304) (56588919/80000000) (1120728091/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c83
end EM

#print axioms EM.RB2_H_c83.tile0
#print axioms EM.RB2_H_c83.tile1
#print axioms EM.RB2_H_c83.tile2
#print axioms EM.RB2_H_c83.tile3
#print axioms EM.RB2_H_c83.tile4
#print axioms EM.RB2_H_c83.tile5
#print axioms EM.RB2_H_c83.tile6
#print axioms EM.RB2_H_c83.tile7
#print axioms EM.RB2_H_c83.tile8
#print axioms EM.RB2_H_c83.tile9
