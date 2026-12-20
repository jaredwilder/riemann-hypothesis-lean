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
namespace RB2_H_c85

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

theorem pt0 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (151/256) 151 256 (11147029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 150 256 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9408404443/10000000000) ≤ Real.cos (2863/1024) ∧ Real.cos (2863/1024) ≤ (-4704202221/5000000000)) ∧ ((1694249527/5000000000) ≤ Real.sin (2863/1024) ∧ Real.sin (2863/1024) ≤ (677699811/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (151/256) 151 256 (8775923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 150 256 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (151/256) 151 256 (7406251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 150 256 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8704614401/10000000000) ≤ Real.cos (117/32) ∧ Real.cos (117/32) ≤ (-340024/390625)) ∧ ((-4922366113/10000000000) ≤ Real.sin (117/32) ∧ Real.sin (117/32) ≤ (-153823941/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (151/256) 151 256 (6492869/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 150 256 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9969891651/10000000000) ≤ Real.cos (12709/2048) ∧ Real.cos (12709/2048) ≤ (2492472913/2500000000)) ∧ ((-775409861/10000000000) ≤ Real.sin (12709/2048) ∧ Real.sin (12709/2048) ≤ (-38770493/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (151/256) 151 256 (5830853/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 150 256 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (151/256) 151 256 (665509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 150 256 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-867541801/1250000000) ≤ Real.cos (505/128) ∧ Real.cos (505/128) ≤ (-6940334407/10000000000)) ∧ ((-3599713819/5000000000) ≤ Real.sin (505/128) ∧ Real.sin (505/128) ≤ (-7199427637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (151/256) 151 256 (2460411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 150 256 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((770672723/1000000000) ≤ Real.cos (11453/2048) ∧ Real.cos (11453/2048) ≤ (7706727231/10000000000)) ∧ ((-6372311621/10000000000) ≤ Real.sin (11453/2048) ∧ Real.sin (11453/2048) ≤ (-318615581/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (151/256) 151 256 (143455/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 150 256 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1418691763/2000000000) ≤ Real.cos (801/1024) ∧ Real.cos (801/1024) ≤ (55417647/78125000)) ∧ ((88107571/125000000) ≤ Real.sin (801/1024) ∧ Real.sin (801/1024) ≤ (7048605681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (151/256) 151 256 (2156979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 150 256 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (151/256) 151 256 (2039063/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 150 256 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (151/256) 151 256 (484263/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 150 256 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2582565597/10000000000) ≤ Real.cos (2279/512) ∧ Real.cos (2279/512) ≤ (-645641399/2500000000)) ∧ ((-2415190921/2500000000) ≤ Real.sin (2279/512) ∧ Real.sin (2279/512) ≤ (-9660763683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (151/256) 151 256 (461931/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 150 256 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3498279261/5000000000) ≤ Real.cos (5619/1024) ∧ Real.cos (5619/1024) ≤ (6996558523/10000000000)) ∧ ((-7144800127/10000000000) ≤ Real.sin (5619/1024) ∧ Real.sin (5619/1024) ≤ (-3572400063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (151/256) 151 256 (221087/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 150 256 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2464406633/2500000000) ≤ Real.cos (173/1024) ∧ Real.cos (173/1024) ≤ (9857626533/10000000000)) ∧ ((6568077/39062500) ≤ Real.sin (173/1024) ∧ Real.sin (173/1024) ≤ (1681427713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (151/256) 151 256 (3396327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 150 256 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (151/256) 151 256 (3269467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 150 256 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (151/256) 151 256 (3154619/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 150 256 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (151/256) 151 256 (762509/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 150 256 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9450604927/10000000000) ≤ Real.cos (1779/512) ∧ Real.cos (1779/512) ≤ (-4725302463/5000000000)) ∧ ((-1634477479/5000000000) ≤ Real.sin (1779/512) ∧ Real.sin (1779/512) ≤ (-3268954957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (151/256) 151 256 (2954301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 150 256 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-310818231/625000000) ≤ Real.cos (8585/2048) ∧ Real.cos (8585/2048) ≤ (-994618339/2000000000)) ∧ ((-8675733917/10000000000) ≤ Real.sin (8585/2048) ∧ Real.sin (8585/2048) ≤ (-2168933479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (151/256) 151 256 (2866257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (90625/524288) :=
  rpow_hi 20 (by norm_num) (75/128) 150 256 (90625/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1609315737/10000000000) ≤ Real.cos (4991/1024) ∧ Real.cos (4991/1024) ≤ (804657869/5000000000)) ∧ ((-9869655661/10000000000) ≤ Real.sin (4991/1024) ∧ Real.sin (4991/1024) ≤ (-493482783/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (151/256) 151 256 (1392473/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2818269/16777216) :=
  rpow_hi 21 (by norm_num) (75/128) 150 256 (2818269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (151/256) 151 256 (2709567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2742487/16777216) :=
  rpow_hi 22 (by norm_num) (75/128) 150 256 (2742487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((99060431/100000000) ≤ Real.cos (12587/2048) ∧ Real.cos (12587/2048) ≤ (9906043101/10000000000)) ∧ ((-1367592813/10000000000) ≤ Real.sin (12587/2048) ∧ Real.sin (12587/2048) ≤ (-341898203/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (151/256) 151 256 (1319723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1335989/8388608) :=
  rpow_hi 23 (by norm_num) (75/128) 150 256 (1335989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (643503/4194304) ≤ (((24:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (151/256) 151 256 (643503/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1303085/8388608) :=
  rpow_hi 24 (by norm_num) (75/128) 150 256 (1303085/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5158398707/10000000000) ≤ Real.cos (2107/2048) ∧ Real.cos (2107/2048) ≤ (1289599677/2500000000)) ∧ ((535428139/625000000) ≤ Real.sin (2107/2048) ∧ Real.sin (2107/2048) ≤ (342674009/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2512773/16777216) ≤ (((25:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (151/256) 151 256 (2512773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2544573/16777216) :=
  rpow_hi 25 (by norm_num) (75/128) 150 256 (2544573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1588017/250000000) ≤ Real.cos (1615/1024) ∧ Real.cos (1615/1024) ≤ (-63520679/10000000000)) ∧ ((4999899127/5000000000) ≤ Real.sin (1615/1024) ∧ Real.sin (1615/1024) ≤ (1999959651/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1227655/8388608) ≤ (((26:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (151/256) 151 256 (1227655/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2486763/16777216) :=
  rpow_hi 26 (by norm_num) (75/128) 150 256 (2486763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-318211883/625000000) ≤ Real.cos (4311/2048) ∧ Real.cos (4311/2048) ≤ (-5091390127/10000000000)) ∧ ((67240961/78125000) ≤ Real.sin (4311/2048) ∧ Real.sin (4311/2048) ≤ (8606843009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (300157/2097152) ≤ (((27:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (151/256) 151 256 (300157/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (304047/2097152) :=
  rpow_hi 27 (by norm_num) (75/128) 150 256 (304047/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1079881887/1250000000) ≤ Real.cos (5353/2048) ∧ Real.cos (5353/2048) ≤ (-1727811019/2000000000)) ∧ ((2518269597/5000000000) ≤ Real.sin (5353/2048) ∧ Real.sin (5353/2048) ≤ (1007307839/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2350295/16777216) ≤ (((28:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (151/256) 151 256 (2350295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (595273/4194304) :=
  rpow_hi 28 (by norm_num) (75/128) 150 256 (595273/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9993118567/10000000000) ≤ Real.cos (3179/1024) ∧ Real.cos (3179/1024) ≤ (-4996559283/5000000000)) ∧ ((74183911/2000000000) ≤ Real.sin (3179/1024) ∧ Real.sin (3179/1024) ≤ (92729889/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2302147/16777216) ≤ (((29:ℕ)):ℝ)^(-((151/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (151/256) 151 256 (2302147/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1166317/8388608) :=
  rpow_hi 29 (by norm_num) (75/128) 150 256 (1166317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 152 256 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5573517/8388608) :=
  rpow_hi 2 (by norm_num) (151/256) 151 256 (5573517/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 152 256 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((3:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1096991/2097152) :=
  rpow_hi 3 (by norm_num) (151/256) 151 256 (1096991/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 152 256 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (462891/1048576) :=
  rpow_hi 4 (by norm_num) (151/256) 151 256 (462891/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 152 256 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3246437/8388608) :=
  rpow_hi 5 (by norm_num) (151/256) 151 256 (3246437/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 152 256 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((6:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2915429/8388608) :=
  rpow_hi 6 (by norm_num) (151/256) 151 256 (2915429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 152 256 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (5324077/16777216) :=
  rpow_hi 7 (by norm_num) (151/256) 151 256 (5324077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 152 256 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4920827/16777216) :=
  rpow_hi 8 (by norm_num) (151/256) 151 256 (4920827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 152 256 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((9:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4590565/16777216) :=
  rpow_hi 9 (by norm_num) (151/256) 151 256 (4590565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 152 256 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4313963/16777216) :=
  rpow_hi 10 (by norm_num) (151/256) 151 256 (4313963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 152 256 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((11:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (4078131/16777216) :=
  rpow_hi 11 (by norm_num) (151/256) 151 256 (4078131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 152 256 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((12:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3874109/16777216) :=
  rpow_hi 12 (by norm_num) (151/256) 151 256 (3874109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 152 256 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((13:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3695453/16777216) :=
  rpow_hi 13 (by norm_num) (151/256) 151 256 (3695453/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 152 256 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((14:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3537397/16777216) :=
  rpow_hi 14 (by norm_num) (151/256) 151 256 (3537397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 152 256 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((15:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (849083/4194304) :=
  rpow_hi 15 (by norm_num) (151/256) 151 256 (849083/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 152 256 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((16:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (102171/524288) :=
  rpow_hi 16 (by norm_num) (151/256) 151 256 (102171/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 152 256 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((17:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (49291/262144) :=
  rpow_hi 17 (by norm_num) (151/256) 151 256 (49291/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 152 256 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((18:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (3050041/16777216) :=
  rpow_hi 18 (by norm_num) (151/256) 151 256 (3050041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 152 256 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((19:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1477153/8388608) :=
  rpow_hi 19 (by norm_num) (151/256) 151 256 (1477153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (19/32) 152 256 (2832911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((20:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1433131/8388608) :=
  rpow_hi 20 (by norm_num) (151/256) 151 256 (1433131/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (19/32) 152 256 (2752021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((21:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2784951/16777216) :=
  rpow_hi 21 (by norm_num) (151/256) 151 256 (2784951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (19/32) 152 256 (2677047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((22:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (677393/4194304) :=
  rpow_hi 22 (by norm_num) (151/256) 151 256 (677393/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 23 (by norm_num) (19/32) 152 256 (2607315/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((23:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2639451/16777216) :=
  rpow_hi 23 (by norm_num) (151/256) 151 256 (2639451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (2542255/16777216) ≤ (((24:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 24 (by norm_num) (19/32) 152 256 (2542255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((24:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2574017/16777216) :=
  rpow_hi 24 (by norm_num) (151/256) 151 256 (2574017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (77543/524288) ≤ (((25:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 25 (by norm_num) (19/32) 152 256 (77543/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((25:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (1256389/8388608) :=
  rpow_hi 25 (by norm_num) (151/256) 151 256 (1256389/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (2424259/16777216) ≤ (((26:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 26 (by norm_num) (19/32) 152 256 (2424259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((26:ℕ)):ℝ)^(-((151/256):ℝ)) ≤ (2455315/16777216) :=
  rpow_hi 26 (by norm_num) (151/256) 151 256 (2455315/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (149/256) 149 256 (2801889/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 148 256 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (149/256) 149 256 (4425785/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 148 256 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (149/256) 149 256 (1871725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 148 256 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (149/256) 149 256 (410939/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 148 256 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (149/256) 149 256 (5913047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 148 256 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (149/256) 149 256 (5405629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 148 256 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (149/256) 149 256 (5001417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 148 256 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (149/256) 149 256 (4670041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 148 256 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (149/256) 149 256 (549033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 148 256 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (149/256) 149 256 (1038811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 148 256 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (149/256) 149 256 (123439/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 148 256 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (149/256) 149 256 (3770247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 148 256 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (149/256) 149 256 (3611081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 148 256 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (149/256) 149 256 (3468947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 148 256 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (149/256) 149 256 (3341059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 148 256 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (149/256) 149 256 (403153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 148 256 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (149/256) 149 256 (779923/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 148 256 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (149/256) 149 256 (377881/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 148 256 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (149/256) 149 256 (1467065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((20:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2968673/16777216) :=
  rpow_hi 20 (by norm_num) (37/64) 148 256 (2968673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (149/256) 149 256 (2851981/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((21:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1443053/8388608) :=
  rpow_hi 21 (by norm_num) (37/64) 148 256 (1443053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (149/256) 149 256 (693949/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((22:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (175595/1048576) :=
  rpow_hi 22 (by norm_num) (37/64) 148 256 (175595/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (149/256) 149 256 (2704901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((23:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2738239/16777216) :=
  rpow_hi 23 (by norm_num) (37/64) 148 256 (2738239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 150 256 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((2:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (11207561/16777216) :=
  rpow_hi 2 (by norm_num) (149/256) 149 256 (11207561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 150 256 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((3:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (8851575/16777216) :=
  rpow_hi 3 (by norm_num) (149/256) 149 256 (8851575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 150 256 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((4:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (7486905/16777216) :=
  rpow_hi 4 (by norm_num) (149/256) 149 256 (7486905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 150 256 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((5:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (6575029/16777216) :=
  rpow_hi 5 (by norm_num) (149/256) 149 256 (6575029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 150 256 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((6:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1478263/4194304) :=
  rpow_hi 6 (by norm_num) (149/256) 149 256 (1478263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 150 256 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((7:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2702817/8388608) :=
  rpow_hi 7 (by norm_num) (149/256) 149 256 (2702817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 150 256 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((8:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2500711/8388608) :=
  rpow_hi 8 (by norm_num) (149/256) 149 256 (2500711/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 150 256 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((9:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2335023/8388608) :=
  rpow_hi 9 (by norm_num) (149/256) 149 256 (2335023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 150 256 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((10:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4392269/16777216) :=
  rpow_hi 10 (by norm_num) (149/256) 149 256 (4392269/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 150 256 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((11:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (4155249/16777216) :=
  rpow_hi 11 (by norm_num) (149/256) 149 256 (4155249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 150 256 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((12:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3950053/16777216) :=
  rpow_hi 12 (by norm_num) (149/256) 149 256 (3950053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 150 256 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((13:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (942563/4194304) :=
  rpow_hi 13 (by norm_num) (149/256) 149 256 (942563/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 150 256 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((14:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1805543/8388608) :=
  rpow_hi 14 (by norm_num) (149/256) 149 256 (1805543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 150 256 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((15:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (433619/2097152) :=
  rpow_hi 15 (by norm_num) (149/256) 149 256 (433619/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 150 256 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((16:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (417633/2097152) :=
  rpow_hi 16 (by norm_num) (149/256) 149 256 (417633/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 150 256 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((17:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3225229/16777216) :=
  rpow_hi 17 (by norm_num) (149/256) 149 256 (3225229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 150 256 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((18:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3119697/16777216) :=
  rpow_hi 18 (by norm_num) (149/256) 149 256 (3119697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 150 256 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((19:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (3023053/16777216) :=
  rpow_hi 19 (by norm_num) (149/256) 149 256 (3023053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (75/128) 150 256 (2899995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((20:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2934135/16777216) :=
  rpow_hi 20 (by norm_num) (149/256) 149 256 (2934135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (75/128) 150 256 (352283/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((21:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1425993/8388608) :=
  rpow_hi 21 (by norm_num) (149/256) 149 256 (1425993/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (75/128) 150 256 (1371241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((22:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (2775801/16777216) :=
  rpow_hi 22 (by norm_num) (149/256) 149 256 (2775801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((-2362665793/2500000000) ≤ Real.cos (719/256) ∧ Real.cos (719/256) ≤ (-9450663171/10000000000)) ∧ ((3268786567/10000000000) ≤ Real.sin (719/256) ∧ Real.sin (719/256) ≤ (408598321/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((266126381/312500000) ≤ Real.cos (565/1024) ∧ Real.cos (565/1024) ≤ (8516044193/10000000000)) ∧ ((1310462497/2500000000) ≤ Real.sin (565/1024) ∧ Real.sin (565/1024) ≤ (5241849989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-8611788323/10000000000) ≤ Real.cos (3763/1024) ∧ Real.cos (3763/1024) ≤ (-4305894161/5000000000)) ∧ ((-2541510471/5000000000) ≤ Real.sin (3763/1024) ∧ Real.sin (3763/1024) ≤ (-5083020941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((7866022753/10000000000) ≤ Real.cos (11505/2048) ∧ Real.cos (11505/2048) ≤ (3933011377/5000000000)) ∧ ((-771825009/1250000000) ≤ Real.sin (11505/2048) ∧ Real.sin (11505/2048) ≤ (-6174600071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-541131289/1000000000) ≤ Real.cos (1097/512) ∧ Real.cos (1097/512) ≤ (-5411312889/10000000000)) ∧ ((4204690619/5000000000) ≤ Real.sin (1097/512) ∧ Real.sin (1097/512) ≤ (8409381239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-4880837703/5000000000) ≤ Real.cos (3441/1024) ∧ Real.cos (3441/1024) ≤ (-1952335081/2000000000)) ∧ ((-2170182777/10000000000) ≤ Real.sin (3441/1024) ∧ Real.sin (3441/1024) ≤ (-271272847/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((721300009/1000000000) ≤ Real.cos (11301/2048) ∧ Real.cos (11301/2048) ≤ (7213000091/10000000000)) ∧ ((-1731556917/2500000000) ≤ Real.sin (11301/2048) ∧ Real.sin (11301/2048) ≤ (-6926227667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((1960055513/2000000000) ≤ Real.cos (205/1024) ∧ Real.cos (205/1024) ≤ (4900138783/5000000000)) ∧ ((994303731/5000000000) ≤ Real.sin (205/1024) ∧ Real.sin (205/1024) ≤ (1988607463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((2252300869/5000000000) ≤ Real.cos (565/512) ∧ Real.cos (565/512) ≤ (4504601739/10000000000)) ∧ ((8927965231/10000000000) ≤ Real.sin (565/512) ∧ Real.sin (565/512) ≤ (557997827/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-9250460469/10000000000) ≤ Real.cos (1409/512) ∧ Real.cos (1409/512) ≤ (-2312615117/2500000000)) ∧ ((3798549871/10000000000) ≤ Real.sin (1409/512) ∧ Real.sin (1409/512) ≤ (237409367/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-4669393667/10000000000) ≤ Real.cos (541/128) ∧ Real.cos (541/128) ≤ (-2334696833/5000000000)) ∧ ((-176857867/200000000) ≤ Real.sin (541/128) ∧ Real.sin (541/128) ≤ (-8842893349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((1955229923/10000000000) ≤ Real.cos (5027/1024) ∧ Real.cos (5027/1024) ≤ (488807481/2500000000)) ∧ ((-9806991177/10000000000) ≤ Real.sin (5027/1024) ∧ Real.sin (5027/1024) ≤ (-1225873897/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((3748701753/5000000000) ≤ Real.cos (11387/2048) ∧ Real.cos (11387/2048) ≤ (7497403507/10000000000)) ∧ ((-6617321261/10000000000) ≤ Real.sin (11387/2048) ∧ Real.sin (11387/2048) ≤ (-330866063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-9615158259/10000000000) ≤ Real.cos (1751/512) ∧ Real.cos (1751/512) ≤ (-4807579129/5000000000)) ∧ ((-343436941/1250000000) ≤ Real.sin (1751/512) ∧ Real.sin (1751/512) ≤ (-2747495527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((4246463281/5000000000) ≤ Real.cos (1139/2048) ∧ Real.cos (1139/2048) ≤ (8492926563/10000000000)) ∧ ((211168931/400000000) ≤ Real.sin (1139/2048) ∧ Real.sin (1139/2048) ≤ (1319805819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((-8586866323/10000000000) ≤ Real.cos (471/128) ∧ Real.cos (471/128) ≤ (-4293433161/5000000000)) ∧ ((-5125009929/10000000000) ≤ Real.sin (471/128) ∧ Real.sin (471/128) ≤ (-640626241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((9986869183/10000000000) ≤ Real.cos (12763/2048) ∧ Real.cos (12763/2048) ≤ (156044831/156250000)) ∧ ((-51229279/1000000000) ≤ Real.sin (12763/2048) ∧ Real.sin (12763/2048) ≤ (-512292789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((247219859/312500000) ≤ Real.cos (45/8) ∧ Real.cos (45/8) ≤ (7911035489/10000000000)) ∧ ((-2446729/4000000) ≤ Real.sin (45/8) ∧ Real.sin (45/8) ≤ (-6116822499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((1369688703/2000000000) ≤ Real.cos (209/256) ∧ Real.cos (209/256) ≤ (1712110879/2500000000)) ∧ ((7286893811/10000000000) ≤ Real.sin (209/256) ∧ Real.sin (209/256) ≤ (1821723453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-342558131/625000000) ≤ Real.cos (4405/2048) ∧ Real.cos (4405/2048) ≤ (-1096186019/2000000000)) ∧ ((1672834783/2000000000) ≤ Real.sin (4405/2048) ∧ Real.sin (4405/2048) ≤ (2091043479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-4871662549/5000000000) ≤ Real.cos (6899/2048) ∧ Real.cos (6899/2048) ≤ (-9743325097/10000000000)) ∧ ((-2251136613/10000000000) ≤ Real.sin (6899/2048) ∧ Real.sin (6899/2048) ≤ (-562784153/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-2212842471/10000000000) ≤ Real.cos (4597/1024) ∧ Real.cos (4597/1024) ≤ (-221284247/1000000000)) ∧ ((-975209353/1000000000) ≤ Real.sin (4597/1024) ∧ Real.sin (4597/1024) ≤ (-9752093529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((9782421273/10000000000) ≤ Real.cos (107/512) ∧ Real.cos (107/512) ≤ (4891210637/5000000000)) ∧ ((1037332399/5000000000) ≤ Real.sin (107/512) ∧ Real.sin (107/512) ≤ (2074664799/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((552697659/1250000000) ≤ Real.cos (2279/2048) ∧ Real.cos (2279/2048) ≤ (4421581273/10000000000)) ∧ ((4484685581/5000000000) ≤ Real.sin (2279/2048) ∧ Real.sin (2279/2048) ≤ (8969371163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((-3807705279/10000000000) ≤ Real.cos (4017/2048) ∧ Real.cos (4017/2048) ≤ (-1903852639/5000000000)) ∧ ((9246695653/10000000000) ≤ Real.sin (4017/2048) ∧ Real.sin (4017/2048) ≤ (4623347827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((-9285302329/10000000000) ≤ Real.cos (5655/2048) ∧ Real.cos (5655/2048) ≤ (-1160662791/1250000000)) ∧ ((3712567933/10000000000) ≤ Real.sin (5655/2048) ∧ Real.sin (5655/2048) ≤ (1856283967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-4582816007/10000000000) ≤ Real.cos (2169/512) ∧ Real.cos (2169/512) ≤ (-2291408003/5000000000)) ∧ ((-4444035257/5000000000) ≤ Real.sin (2169/512) ∧ Real.sin (2169/512) ≤ (-8888070513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((256363321/1250000000) ≤ Real.cos (5037/1024) ∧ Real.cos (5037/1024) ≤ (2050906569/10000000000)) ∧ ((-9787429809/10000000000) ≤ Real.sin (5037/1024) ∧ Real.sin (5037/1024) ≤ (-611714363/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((1891215391/2500000000) ≤ Real.cos (713/128) ∧ Real.cos (713/128) ≤ (1512972313/2000000000)) ∧ ((-6540097057/10000000000) ≤ Real.sin (713/128) ∧ Real.sin (713/128) ≤ (-204378033/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((2489811107/2500000000) ≤ Real.cos (12683/2048) ∧ Real.cos (12683/2048) ≤ (9959244429/10000000000)) ∧ ((-180382973/2000000000) ≤ Real.sin (12683/2048) ∧ Real.sin (12683/2048) ≤ (-56369679/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((4374974381/5000000000) ≤ Real.cos (1035/2048) ∧ Real.cos (1035/2048) ≤ (8749948763/10000000000)) ∧ ((4841321787/10000000000) ≤ Real.sin (1035/2048) ∧ Real.sin (1035/2048) ≤ (1210330447/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp308 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-((149/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (149/256) 149 256 (2638721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((24:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (333961/2097152) :=
  rpow_hi 24 (by norm_num) (37/64) 148 256 (333961/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (75/128) 150 256 (2671973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((23:ℕ)):ℝ)^(-((149/256):ℝ)) ≤ (1352453/8388608) :=
  rpow_hi 23 (by norm_num) (149/256) 149 256 (1352453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (151/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-105/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11147029/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-321431131/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-800301533/1250000000) := imul_px (-321431131/500000000) (-800301533/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1780717443/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1743842889/10000000000) := imul_px (-1780717443/10000000000) (-1743842889/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (178568869/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (449698467/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1780717443/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1743842889/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8775923/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-494937457/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4914591577/10000000000) := imul_px (-494937457/1000000000) (-4914591577/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (175365149/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1798991539/10000000000) := imul_nn (175365149/1000000000) (1798991539/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-137799719/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1317003841/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-27065953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1102973/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7406251/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (757132857/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3827323489/10000000000) := imul_nn (757132857/2000000000) (3827323489/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2235455223/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (45662039/200000000) := imul_nn (2235455223/10000000000) (45662039/200000000) hp4 hs4 (by norm_num)
  have hS4 : (481533419/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (78447489/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (220838927/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11691253/50000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6492869/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-850132697/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-209887087/625000000) := imul_px (-850132697/2500000000) (-209887087/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1935656983/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1886408633/10000000000) := imul_px (-1935656983/10000000000) (-1886408633/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-992863693/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-52992109/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (272732287/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (451841967/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5830853/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (173166879/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (872735637/2500000000) := imul_nn (173166879/500000000) (872735637/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-9126827/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-15559693/625000000) := imul_px (-9126827/312500000) (-15559693/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2470473887/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (660767201/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-19326177/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (202886879/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (665509/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-786005657/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-380852507/2500000000) := imul_px (-786005657/5000000000) (-380852507/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (345430091/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2805124167/10000000000) := imul_nn (345430091/1250000000) (2805124167/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (898462573/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (139957347/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2744114551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1504005523/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2460411/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1033563543/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1010400859/5000000000) := imul_px (-1033563543/5000000000) (-1010400859/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2143203931/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-209732463/1000000000) := imul_px (-2143203931/10000000000) (-209732463/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1168664513/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-450571471/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (30045531/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (56917901/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (143455/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (419171183/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2139785999/10000000000) := imul_nn (419171183/2000000000) (2139785999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-443554773/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-864032963/5000000000) := imul_px (-443554773/2500000000) (-864032963/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (463595701/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1238643057/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-146663559/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-81737951/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2156979/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (180996603/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1854497259/10000000000) := imul_nn (180996603/1000000000) (1854497259/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (71933781/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1842949343/10000000000) := imul_nn (71933781/400000000) (1842949343/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (342144679/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (773285079/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (625036053/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1025569833/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2039063/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-257544687/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-621099317/5000000000) := imul_px (-257544687/2000000000) (-621099317/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2069108527/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1054555781/5000000000) := imul_nn (2069108527/10000000000) (1054555781/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1449433997/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (925470841/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (134707229/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (626936279/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (484263/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-573307483/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2263644079/10000000000) := imul_px (-573307483/2500000000) (-2263644079/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-460612799/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-104504069/2500000000) := imul_px (-460612799/10000000000) (-104504069/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-168759187/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-412702397/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2233531781/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2716665119/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (461931/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-592923593/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-550669601/10000000000) := imul_px (-592923593/10000000000) (-550669601/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2154270717/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-424600831/2000000000) := imul_px (-2154270717/10000000000) (-424600831/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-179589941/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-481685999/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9907633/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (148415241/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (221087/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1461896463/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (375962561/2500000000) := imul_nn (1461896463/10000000000) (375962561/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-383788173/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1493425879/10000000000) := imul_px (-383788173/2500000000) (-1493425879/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (5035387/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (270239123/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-363972907/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-179952983/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3396327/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (996209943/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2019851013/10000000000) := imul_nn (996209943/5000000000) (2019851013/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (5039139/156250000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (45257207/1250000000) := imul_nn (5039139/156250000) (45257207/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2017596821/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2560329259/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-283346683/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-537707259/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3269467/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (917496463/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (479840877/5000000000) := imul_nn (917496463/10000000000) (479840877/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (425475319/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (347611063/2000000000) := imul_nn (425475319/2500000000) (347611063/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (733773321/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3520011013/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (35532159/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (150043507/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3154619/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-665752263/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-624506757/10000000000) := imul_px (-665752263/10000000000) (-624506757/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1761261753/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (17933831/100000000) := imul_nn (1761261753/10000000000) (17933831/100000000) hp17 hs17 (by norm_num)
  have hS17 : (2269341021/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (22621127/78125000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2329776297/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (748432789/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (762509/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1683658089/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1650135443/10000000000) := imul_px (-1683658089/10000000000) (-1650135443/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (730648987/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (77161681/1000000000) := imul_nn (730648987/10000000000) (77161681/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (146420733/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1245368813/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (765106321/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1882673983/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2954301/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-84456103/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1658432021/10000000000) := imul_px (-84456103/500000000) (-1658432021/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-598800481/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-22371257/400000000) := imul_px (-598800481/10000000000) (-22371257/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-137929891/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-51632901/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2461624803/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3206066541/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2866257/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (90625/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-874614237/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-166949603/2000000000) := imul_px (-874614237/10000000000) (-166949603/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-150822789/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1473610459/10000000000) := imul_px (-150822789/1000000000) (-1473610459/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-395610673/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1247811223/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (953396913/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (866228041/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1392473/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2818269/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (125330601/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (286997787/10000000000) := imul_nn (125330601/5000000000) (286997787/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-830320281/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1635553129/10000000000) := imul_px (-830320281/5000000000) (-1635553129/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1727392163/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-240203359/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-707243649/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (96902953/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2709567/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2742487/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (177002364006603250099/4096000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5781941/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5657/1024) (10827/1048576) (by norm_num) hx22
  have hc22r : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7327861891/10000000000) := cos_encl2 _ (5657/1024) (isub (1796347713/2500000000) (7327861891/10000000000) (imul_nn (145128659/200000000) (7256819793/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35521049/5000000000) (35521049/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6805006221/10000000000) := sin_encl2 _ (5657/1024) (iadd (-6955232591/10000000000) (-6805006221/10000000000) (imul_py (-860037849/1250000000) (-343996801/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-74929799/10000000000) (74929799/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7327861891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6805006221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1160460587/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1197848677/10000000000) := imul_nn (1160460587/10000000000) (1197848677/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-568468421/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-274756853/2500000000) := imul_px (-568468421/5000000000) (-274756853/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-70866447/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (237035241/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1844180491/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1002124459/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1319723/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1335989/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (89773902643348430089/2048000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (402097/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (12587/2048) (687/65536) (by norm_num) hx23
  have hc23r : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920379287/10000000000) := cos_encl2 _ (12587/2048) (isub (1236395329/1250000000) (9920379287/10000000000) (imul_nn (4952749409/5000000000) (9906043101/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-7168093/5000000000) (7168093/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263674719/10000000000) := sin_encl2 _ (12587/2048) (iadd (-367858941/2500000000) (-1263674719/10000000000) (imul_py (-1367592813/10000000000) (-136751767/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-103842951/10000000000) (103842951/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9920379287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1263674719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (389027441/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (789971209/5000000000) := imul_nn (389027441/2500000000) (789971209/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-58586061/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-99402701/5000000000) := imul_px (-58586061/2500000000) (-99402701/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (247294547/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1816977659/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-415704947/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1200929861/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (643503/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1303085/8388608) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (181984896487160318263/4096000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (469183/1048576) (491329/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (469/1024) (11073/1048576) (by norm_num) hx24
  have hc24r : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4508021973/5000000000) := cos_encl2 _ (469/1024) (isub (8922158881/10000000000) (4508021973/5000000000) (imul_nn (56055321/62500000) (8969351467/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-46692479/10000000000) (46692479/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2258168949/5000000000) := sin_encl2 _ (469/1024) (iadd (865331603/2000000000) (2258168949/5000000000) (imul_nn (4421374687/10000000000) (2210810613/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-369987/39062500) (369987/39062500) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4508021973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2258168949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (684432507/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (700275399/5000000000) := imul_nn (684432507/5000000000) (700275399/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (663809159/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (350783597/5000000000) := imul_nn (663809159/10000000000) (350783597/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1179021601/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3217528457/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-176839447/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-499362667/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2512773/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2544573/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (23040310794921710041/512000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533767/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2107/2048) (5625/524288) (by norm_num) hx25
  have hc25r : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8203611/15625000) := cos_encl2 _ (2107/2048) (isub (316636843/625000000) (8203611/15625000) (imul_nn (257905091/500000000) (1289599677/2500000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22978083/2500000000) (22978083/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (107777423/125000000) := sin_encl2 _ (2107/2048) (iadd (531938347/625000000) (107777423/125000000) (imul_nn (8566357167/10000000000) (342674009/400000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-11068723/2000000000) (11068723/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (8203611/15625000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (107777423/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (94847263/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (796306117/10000000000) := imul_nn (94847263/1250000000) (796306117/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1274719539/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (326928521/2500000000) := imul_nn (1274719539/10000000000) (326928521/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (1558410653/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2006917287/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-139996037/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (808351417/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1227655/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2486763/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (186568382056670010231/4096000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642265/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1615/1024) (11495/1048576) (by norm_num) hx26
  have hc26r : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4610579/1000000000) := cos_encl2 _ (1615/1024) (isub (-43285833/2500000000) (4610579/1000000000) (imul_py (-1588017/250000000) (-31758431/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-27405663/2500000000) (27405663/2500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (50002473/50000000) := sin_encl2 _ (1615/1024) (iadd (124981263/125000000) (50002473/50000000) (imul_nn (1999839477/2000000000) (1999959651/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-139269/2000000000) (139269/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (4610579/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (50002473/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-320797/125000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (3416961/5000000000) := imul_px (-320797/125000000) (3416961/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (731629717/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (370574891/2500000000) := imul_nn (731629717/5000000000) (370574891/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (1545578773/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (251291781/625000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1323263397/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2290650981/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (300157/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (304047/2097152) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (23591188307243972249/512000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195701/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4311/2048) (11531/1048576) (by norm_num) hx27
  have hc27r : (-5186038019/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999286877/2000000000) := cos_encl2 _ (4311/2048) (isub (-5186038019/10000000000) (-999286877/2000000000) (imul_py (-318211883/625000000) (-1272770569/2500000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-94647891/10000000000) (94647891/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550333501/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8662832103/10000000000) := sin_encl2 _ (4311/2048) (iadd (8550333501/10000000000) (8662832103/10000000000) (imul_nn (1721264519/2000000000) (8606843009/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-27994547/5000000000) (27994547/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5186038019/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-999286877/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550333501/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8662832103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-751876499/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-357559861/5000000000) := imul_px (-751876499/10000000000) (-357559861/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (9790201/80000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (62797263/500000000) := imul_nn (9790201/80000000) (62797263/500000000) hp27 hs27 (by norm_num)
  have hS27 : (2339281047/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1652774387/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1273519261/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3546596241/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2350295/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (595273/4194304) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (95406013433054267927/2048000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (688095/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5353/2048) (2911/262144) (by norm_num) hx28
  have hc28r : (-1086872971/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4291296887/5000000000) := cos_encl2 _ (5353/2048) (isub (-1086872971/1250000000) (-4291296887/5000000000) (imul_py (-1079881887/1250000000) (-4319261223/5000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-1747771/312500000) (1747771/312500000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (98805911/200000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2566236153/5000000000) := sin_encl2 _ (5353/2048) (iadd (98805911/200000000) (2566236153/5000000000) (imul_nn (5036228661/10000000000) (1007307839/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-95933111/10000000000) (95933111/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1086872971/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-4291296887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (98805911/200000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2566236153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1234028119/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-48092907/400000000) := imul_px (-1234028119/10000000000) (-48092907/400000000) hp28 hc28 (by norm_num)
  have hi28 : (346039293/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (728421733/10000000000) := imul_nn (346039293/5000000000) (728421733/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (17269577/156250000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2103226099/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (809779277/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2137508987/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2302147/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1166317/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (24102682639057661233/512000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3243507/1048576) (3267085/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (3179/1024) (11789/1048576) (by norm_num) hx29
  have hc29r : (-9997288767/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998831679/1000000000) := cos_encl2 _ (3179/1024) (isub (-9997288767/10000000000) (-998831679/1000000000) (imul_py (-9993118567/10000000000) (-999248699/1000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-20851/50000000) (20851/50000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (258544813/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (96654171/2000000000) := sin_encl2 _ (3179/1024) (iadd (258544813/10000000000) (96654171/2000000000) (imul_nn (23181007/625000000) (92729889/2500000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-112351299/10000000000) (112351299/10000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9997288767/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-998831679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (258544813/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (96654171/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-347495313/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1370583387/10000000000) := imul_px (-347495313/2500000000) (-1370583387/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (35477171/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (67191961/10000000000) := imul_nn (35477171/10000000000) (67191961/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-71182081/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (91580339/1250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3274594279/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (868441987/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-303359873/10000000000) (58947661/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (11444890881/2500000000) (60733693159/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-10077364077/2500000000) (-39746918223/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (5166747343/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (10552335129/5000000000) := iadd (5166747343/10000000000) (10552335129/5000000000) (iadd (45476203651/10000000000) (60851588481/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1991221397/5000000000) (2049467821/2000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-898973151/5000000000) (-1343095309/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (1028837959/10000000000) (1948566869/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-2293957177/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (1377055931/1250000000) := isub (-2293957177/5000000000) (1377055931/1250000000) (isub (-527869497/2000000000) (12045285407/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (151/256) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (23/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (281076671/5000000000) (575539113/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (495978819/10000000000) (939801623/10000000000) hT hi29 (by norm_num)
  have hY := iadd (1058132161/10000000000) (23677199/156250000) u1 u2 (by norm_num)
  have v1 := imul_px (-972070629/500000000) (-4790265899/2500000000) hT hr29 (by norm_num)
  have v2 := imul_py (-3477709/1250000000) (-14551183/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-19426861397/10000000000) (-4783310481/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1221160889/5000000000) (-2403259277/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2448440817/12500000) (-978435030281/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (24028511047/10000000000) (2513256073/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4190708743/156250000) (272262946581/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (85246359/10000000000) (33774121/2000000000) hwi hi29 (by norm_num)
  have hZ := iadd (268290605911/10000000000) (136215908593/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3493378823/10000000000) (-658661561/2000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-13161243191/10000000000) (-54237667/78125000) hw hi29 (by norm_num)
  have hZI := isub (3449042553/10000000000) (4933967693/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5180026991/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (5339613557/2500000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4988617649/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (5189558571/2500000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5180026991/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4988617649/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (75/128) (151/256) (28645/2048) (1166317/8388608) (5180026991/10000000000) (4988617649/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (151/256) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-105/256) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5573517/8388608) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6411239799/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3192550233/5000000000) := imul_px (-6411239799/10000000000) (-3192550233/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1775902431/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-869563813/5000000000) := imul_px (-1775902431/10000000000) (-869563813/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3588760201/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1807449767/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1775902431/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-869563813/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1096991/2097152) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-49281803/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4893545897/10000000000) := imul_px (-49281803/100000000) (-4893545897/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (349228371/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1791287877/10000000000) := imul_nn (349228371/2000000000) (1791287877/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1339420099/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1278646363/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-465009/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (52160251/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (462891/1048576) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (470652441/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3806653857/10000000000) := imul_nn (470652441/1250000000) (3806653857/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (555845621/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (454154391/2000000000) := imul_nn (555845621/2500000000) (454154391/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2425799429/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1264003747/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (548405477/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1161466103/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3246437/8388608) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1689609691/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1668573489/5000000000) := imul_px (-1689609691/5000000000) (-1668573489/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1923526061/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-468646541/2500000000) := imul_px (-1923526061/10000000000) (-468646541/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-953419953/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-202284871/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (270095847/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (224173021/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2915429/8388608) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3439182107/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3466594937/10000000000) := imul_nn (3439182107/10000000000) (3466594937/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-290021499/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1545117/62500000) := imul_px (-290021499/10000000000) (-1545117/62500000) hp6 hs6 (by norm_num)
  have hS6 : (1242881077/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2657455453/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4981413/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100563661/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5324077/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1560107607/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1511874159/10000000000) := imul_px (-1560107607/10000000000) (-1511874159/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2742514851/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2783882987/10000000000) := imul_nn (2742514851/10000000000) (2783882987/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (925654547/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (572790647/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2722589199/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2985010309/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4920827/16777216) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2050404101/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2004453617/10000000000) := imul_px (-2050404101/10000000000) (-2004453617/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2125865487/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1040178733/5000000000) := imul_px (-2125865487/10000000000) (-1040178733/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-562374777/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-858872323/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (582738/9765625) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (904652843/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4590565/16777216) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (25974303/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2121498987/10000000000) := imul_nn (25974303/125000000) (2121498987/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-439764071/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-171329747/1000000000) := imul_px (-439764071/2500000000) (-171329747/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (476597343/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (157828333/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-290583143/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-808644627/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4313963/16777216) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (7175037/40000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (22973647/125000000) := imul_nn (7175037/40000000) (22973647/125000000) hp10 hc10 (by norm_num)
  have hi10 : (891120903/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1826447247/10000000000) := imul_nn (891120903/5000000000) (1826447247/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (171684621/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (387564803/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (309954617/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50890131/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4078131/16777216) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1275717747/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-9614201/78125000) := imul_px (-1275717747/10000000000) (-9614201/78125000) hp11 hc11 (by norm_num)
  have hi11 : (409963683/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (522361979/2500000000) := imul_nn (409963683/2000000000) (522361979/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1471236189/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (233737587/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2669727649/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (388406317/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3874109/16777216) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1135538937/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-448355671/2000000000) := imul_px (-1135538937/5000000000) (-448355671/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-114040847/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-413978437/10000000000) := imul_px (-114040847/2500000000) (-413978437/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-159968337/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-371877659/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2213564261/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2693272099/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3695453/16777216) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-587012569/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-272589907/5000000000) := imul_px (-587012569/10000000000) (-272589907/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2132794179/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2101839307/10000000000) := imul_px (-2132794179/10000000000) (-2101839307/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-693427127/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-917057473/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (40385041/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (73929099/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3537397/16777216) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (361725761/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (744213687/5000000000) := imul_nn (361725761/2500000000) (744213687/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-379852199/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1478109089/10000000000) := imul_px (-379852199/2500000000) (-1478109089/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (6004879/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (571369901/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-719319357/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-886676297/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (849083/4194304) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (12321591/62500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (399719421/2000000000) := imul_nn (12321591/62500000) (399719421/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (79777831/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3582479/100000000) := imul_nn (79777831/2500000000) (3582479/100000000) hp15 hs15 (by norm_num)
  have hS15 : (40630067/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1284983503/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-111952739/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-528428397/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (102171/524288) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (453806553/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (118668017/1250000000) := imul_nn (453806553/5000000000) (118668017/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1683568239/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (859666559/5000000000) := imul_nn (1683568239/10000000000) (859666559/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (367389557/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1759655571/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (564040849/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1190904721/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (49291/262144) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-658424823/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-617633383/10000000000) := imul_px (-658424823/10000000000) (-617633383/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1741877159/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (221705583/1250000000) := imul_nn (1741877159/10000000000) (221705583/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2280691633/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2901677759/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (288239751/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (592909877/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3050041/16777216) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-832377997/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-40790231/250000000) := imul_px (-832377997/5000000000) (-40790231/250000000) hp18 hc18 (by norm_num)
  have hi18 : (722445931/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (762954021/10000000000) := imul_nn (722445931/10000000000) (762954021/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (615935639/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1270068519/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3028363939/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1863751703/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1477153/8388608) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1669805977/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1639466409/10000000000) := imul_px (-1669805977/10000000000) (-1639466409/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-147988213/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-138221389/2500000000) := imul_px (-147988213/2500000000) (-138221389/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-526935169/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-36939789/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2436411087/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (63492357/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2832911/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1433131/8388608) := rpow_mid 20 (by norm_num) rp120 rp121 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-216109789/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-825036567/10000000000) := imul_px (-216109789/2500000000) (-825036567/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-745340739/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-364116623/2500000000) := imul_px (-745340739/5000000000) (-364116623/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-959154747/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1194434457/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (945729609/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (859075679/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2752021/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2784951/16777216) := rpow_mid 21 (by norm_num) rp122 rp123 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (123848881/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (35450607/1250000000) := imul_nn (123848881/5000000000) (35450607/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-1641008219/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-101013551/625000000) := imul_px (-1641008219/10000000000) (-101013551/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-417652933/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-910829601/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-69527861/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (50967271/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2677047/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (677393/4194304) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (177002364006603250099/4096000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5781941/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5657/1024) (10827/1048576) (by norm_num) hx22
  have hc22r : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7327861891/10000000000) := cos_encl2 _ (5657/1024) (isub (1796347713/2500000000) (7327861891/10000000000) (imul_nn (145128659/200000000) (7256819793/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35521049/5000000000) (35521049/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6805006221/10000000000) := sin_encl2 _ (5657/1024) (iadd (-6955232591/10000000000) (-6805006221/10000000000) (imul_py (-860037849/1250000000) (-343996801/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-74929799/10000000000) (74929799/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7327861891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6805006221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (229306567/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (14793403/125000000) := imul_nn (229306567/2000000000) (14793403/125000000) hp22 hc22 (by norm_num)
  have hi22 : (-561645731/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-67864811/625000000) := imul_px (-561645731/5000000000) (-67864811/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-524078897/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (272642639/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-227321259/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-491951217/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2607315/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2639451/16777216) := rpow_mid 23 (by norm_num) rp126 rp127 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (89773902643348430089/2048000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (402097/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (12587/2048) (687/65536) (by norm_num) hx23
  have hc23r : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920379287/10000000000) := cos_encl2 _ (12587/2048) (isub (1236395329/1250000000) (9920379287/10000000000) (imul_nn (4952749409/5000000000) (9906043101/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-7168093/5000000000) (7168093/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263674719/10000000000) := sin_encl2 _ (12587/2048) (iadd (-367858941/2500000000) (-1263674719/10000000000) (imul_py (-1367592813/10000000000) (-136751767/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-103842951/10000000000) (103842951/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9920379287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1263674719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1537166637/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1560709181/10000000000) := imul_nn (1537166637/10000000000) (1560709181/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-231491483/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-196385267/10000000000) := imul_px (-231491483/10000000000) (-196385267/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (50654387/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (91667591/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-410012311/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1180287701/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2542255/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2574017/16777216) := rpow_mid 24 (by norm_num) rp128 rp129 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (181984896487160318263/4096000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (469183/1048576) (491329/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (469/1024) (11073/1048576) (by norm_num) hx24
  have hc24r : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4508021973/5000000000) := cos_encl2 _ (469/1024) (isub (8922158881/10000000000) (4508021973/5000000000) (imul_nn (56055321/62500000) (8969351467/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-46692479/10000000000) (46692479/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2258168949/5000000000) := sin_encl2 _ (469/1024) (iadd (865331603/2000000000) (2258168949/5000000000) (imul_nn (4421374687/10000000000) (2210810613/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-369987/39062500) (369987/39062500) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4508021973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2258168949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (54079063/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1383271837/10000000000) := imul_nn (54079063/400000000) (1383271837/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (655619381/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (21653493/312500000) := imul_nn (655619381/10000000000) (21653493/312500000) hp24 hs24 (by norm_num)
  have hS24 : (473012863/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3216623657/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-697221087/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-19495037/400000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (77543/524288) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (1256389/8388608) := rpow_mid 25 (by norm_num) rp130 rp131 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (23040310794921710041/512000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533767/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2107/2048) (5625/524288) (by norm_num) hx25
  have hc25r : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8203611/15625000) := cos_encl2 _ (2107/2048) (isub (316636843/625000000) (8203611/15625000) (imul_nn (257905091/500000000) (1289599677/2500000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-22978083/2500000000) (22978083/2500000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (107777423/125000000) := sin_encl2 _ (2107/2048) (iadd (531938347/625000000) (107777423/125000000) (imul_nn (8566357167/10000000000) (342674009/400000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-11068723/2000000000) (11068723/2000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (8203611/15625000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (107777423/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (374648601/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (6143407/78125000) := imul_nn (374648601/5000000000) (6143407/78125000) hp25 hc25 (by norm_num)
  have hi25 : (1258791969/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1291373909/10000000000) := imul_nn (1258791969/10000000000) (1291373909/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3114361517/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4002979753/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-27130041/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (25124937/312500000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2424259/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2455315/16777216) := rpow_mid 26 (by norm_num) rp132 rp133 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (186568382056670010231/4096000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642265/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1615/1024) (11495/1048576) (by norm_num) hx26
  have hc26r : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4610579/1000000000) := cos_encl2 _ (1615/1024) (isub (-43285833/2500000000) (4610579/1000000000) (imul_py (-1588017/250000000) (-31758431/5000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-27405663/2500000000) (27405663/2500000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (50002473/50000000) := sin_encl2 _ (1615/1024) (iadd (124981263/125000000) (50002473/50000000) (imul_nn (1999839477/2000000000) (1999959651/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-139269/2000000000) (139269/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (4610579/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (50002473/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-6334803/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (6747499/10000000000) := imul_px (-6334803/2500000000) (6747499/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (144475437/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (182944271/1250000000) := imul_nn (144475437/1000000000) (182944271/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (617804461/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1002431813/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (261820833/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (283444019/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-822307347/5000000000) (-1254915311/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (18301570263/10000000000) (15857917821/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (-82352439/1250000000) (87717487/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (15998136057/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (6127271061/2000000000) := iadd (15998136057/10000000000) (6127271061/2000000000) (iadd (16656955569/10000000000) (30460920331/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43185225647/10000000000) (56083318913/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-7266021/78125000) (-531823567/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (1878180681/500000000) (2378275523/625000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (2832320423/5000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (19449755981/10000000000) := isub (2832320423/5000000000) (19449755981/10000000000) (isub (21858524607/5000000000) (57013369601/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (151/256) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (23/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-2767529/10000000000) (10393037/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (20197990597/10000000000) (20470463449/10000000000) hT hi26 (by norm_num)
  have hY := iadd (5048805767/2500000000) (10240428243/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-354414907/10000000000) (9437603/1000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-60028589/1000000000) (-293465731/5000000000) hM hi26 (by norm_num)
  have hYI := isub (46503311/2000000000) (4341637/62500000) v1 v2 (by norm_num)
  have hm := imul_py (-487060547/2000000000) (-1198120117/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958745634557/10000000000) (-1956863041519/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12560358047/5000000000) (13112640381/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-660831711/5000000000) (4963307089/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (725865287/2000000000) (3838211897/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (2307663013/10000000000) (4400759493/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-13290559/2000000000) (8847753/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-286673033751/10000000000) (-2208739399/78125000) hw hi26 (by norm_num)
  have hZI := isub (282652190277/10000000000) (286690729257/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5765104169/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (2570869221/1250000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6223246393/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (20252378247/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5765104169/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6223246393/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (151/256) (19/32) (28645/2048) (2455315/16777216) (5765104169/10000000000) (6223246393/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt134.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt134.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt134.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt134.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1613853677/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1286622487/2000000000) := imul_px (-1613853677/2500000000) (-1286622487/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1805009861/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-445686401/2500000000) := imul_px (-1805009861/10000000000) (-445686401/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (886146323/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (713377513/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1805009861/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-445686401/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt137.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt137.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt137.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt137.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4999215179/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-310663303/625000000) := imul_px (-4999215179/10000000000) (-310663303/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1748478563/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (355280593/2000000000) := imul_nn (1748478563/10000000000) (355280593/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1454629887/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1403725283/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-28265649/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6342639/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp141 rp142 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt140.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt140.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt140.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt140.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (763271471/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3848129573/10000000000) := imul_nn (763271471/2000000000) (3848129573/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2294728313/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2325504871/10000000000) := imul_nn (2294728313/10000000000) (2325504871/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (590431867/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (244440429/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (447639403/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (289895279/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt143.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt143.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt143.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt143.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-427866533/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-84771783/250000000) := imul_px (-427866533/1250000000) (-84771783/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1977268847/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1946471541/10000000000) := imul_px (-1977268847/10000000000) (-1946471541/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-265301199/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-94646703/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (32616021/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (372690691/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp147 rp148 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt146.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt146.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt146.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt146.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3515360083/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3541538549/10000000000) := imul_nn (3515360083/10000000000) (3541538549/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-127376147/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-57953841/2500000000) := imul_px (-127376147/5000000000) (-57953841/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2454155287/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2595071519/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3087937/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (140875327/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp150 rp151 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt149.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt149.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt149.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt149.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-806545663/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1582019309/10000000000) := imul_px (-806545663/5000000000) (-1582019309/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1398083593/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (565661757/2000000000) := imul_nn (1398083593/5000000000) (565661757/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (841063961/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (101305221/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (140117153/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (185574007/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2071290859/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2039158179/10000000000) := imul_px (-2071290859/10000000000) (-2039158179/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-54807447/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1080019569/5000000000) := imul_px (-54807447/250000000) (-1080019569/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-615113449/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1026105969/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (30502259/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (404572487/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt155.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt155.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt155.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt155.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1078865551/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (109462811/500000000) := imul_nn (1078865551/5000000000) (109462811/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-177369691/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1742703251/10000000000) := imul_px (-177369691/1000000000) (-1742703251/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (231876051/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1163150251/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-116365173/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-933558277/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt158.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt158.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt158.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt158.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (913876057/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1859507027/10000000000) := imul_nn (913876057/5000000000) (1859507027/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1859524317/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1846981/9765625) := imul_nn (1859524317/10000000000) (1846981/9765625) hp10 hs10 (by norm_num)
  have hS10 : (1377628159/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1511328639/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (695872587/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (957750267/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt161.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt161.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt161.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt161.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-83015257/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-324794773/2500000000) := imul_px (-83015257/625000000) (-324794773/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (419651069/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1064240209/5000000000) := imul_nn (419651069/2000000000) (1064240209/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (713506103/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (861739093/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (698531983/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (617246137/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt164.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt164.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt164.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt164.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1165379783/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2304207447/10000000000) := imul_px (-1165379783/5000000000) (-2304207447/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-488337957/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-464080789/10000000000) := imul_px (-488337957/10000000000) (-464080789/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5648421/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-580729261/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (92231599/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (327768737/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp168 rp169 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt167.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt167.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt167.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt167.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35489583/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-108667593/2000000000) := imul_px (-35489583/625000000) (-108667593/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-275318769/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2175791087/10000000000) := imul_px (-275318769/1250000000) (-2175791087/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-91973793/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-562033613/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (103239823/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (446358809/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp171 rp172 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt170.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt170.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt170.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt170.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (759677777/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1548639143/10000000000) := imul_nn (759677777/5000000000) (1548639143/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1540368539/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-302219473/2000000000) := imul_px (-1540368539/10000000000) (-302219473/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (23887433/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (424571917/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-359282179/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-266184639/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp174 rp175 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt173.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt173.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt173.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt173.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2031674917/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (257107477/1250000000) := imul_nn (2031674917/10000000000) (257107477/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (364951877/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (77626153/2000000000) := imul_nn (364951877/10000000000) (77626153/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2079449783/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2481431733/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1072176839/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-676607791/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp177 rp178 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt176.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt176.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt176.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt176.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (921491843/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (94849837/1000000000) := imul_nn (921491843/10000000000) (94849837/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (109783699/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (223080669/1250000000) := imul_nn (109783699/625000000) (223080669/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1500470813/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3429930103/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (136872469/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1108037561/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt179.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt179.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt179.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt179.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-43600041/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-84098511/1250000000) := imul_px (-43600041/625000000) (-84098511/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1794317753/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (455218243/2500000000) := imul_nn (1794317753/10000000000) (455218243/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (230334097/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (551428403/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1239340049/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2928910533/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp183 rp184 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt182.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt182.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt182.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt182.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-216175557/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-68107283/400000000) := imul_px (-216175557/1250000000) (-68107283/400000000) hp18 hc18 (by norm_num)
  have hi18 : (730541921/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (377927333/5000000000) := imul_nn (730541921/10000000000) (377927333/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (286968257/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (52722997/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3209222019/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3684765199/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp186 rp187 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt185.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt185.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt185.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt185.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-13412549/78125000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-211369029/1250000000) := imul_px (-13412549/78125000) (-211369029/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-314828681/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-60534843/1000000000) := imul_px (-314828681/5000000000) (-60534843/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-571434879/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-159123073/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2579564657/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3079416769/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt188.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt188.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt188.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt188.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-108138377/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-839778009/10000000000) := imul_px (-108138377/1250000000) (-839778009/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1552141511/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-762806777/5000000000) := imul_px (-1552141511/10000000000) (-762806777/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1003988387/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1476270301/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (513711573/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (310760643/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp192 rp193 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt191.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt191.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt191.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt191.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (290394341/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (77786737/2500000000) := imul_nn (290394341/10000000000) (77786737/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-211873593/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1671876349/10000000000) := imul_px (-211873593/1250000000) (-1671876349/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1717582433/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1165123353/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-333782799/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-59036567/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp195 rp196 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt194.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt194.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt194.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt194.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (606159501/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1239102691/10000000000) := imul_nn (606159501/5000000000) (1239102691/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1139600801/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-222592577/2000000000) := imul_px (-1139600801/10000000000) (-222592577/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-505263431/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (36989669/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1807166399/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1231036019/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-15605017/5000000000) (21315801/1000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-6320615219/2500000000) (-17218274787/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (6667754511/2500000000) (13630129601/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (678673567/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (410205697/400000000) := iadd (678673567/5000000000) (410205697/400000000) (iadd (-2531367091/1000000000) (-17005116777/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-441793259/625000000) (1034979247/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (257267293/5000000000) (30495933/400000000) hM hI22 (by norm_num)
  have f3 := icmul (-12535608811/5000000000) (-2448518347/1000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (16654093001/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (25591662283/10000000000) := isub (16654093001/10000000000) (25591662283/10000000000) (isub (-7831090469/10000000000) (520444661/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-32671653/625000000) (-506711457/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-15943143189/10000000000) (-15566807539/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-16465889637/10000000000) (-4018379749/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8478241653/5000000000) (3467037161/2000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (93036741/2000000000) (7512017/156250000) hM hi22 (by norm_num)
  have hYI := isub (8237857109/5000000000) (168700021/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979843933657/5000000000) (-244840839207/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (10927200317/5000000000) (1434533/625000) hT h2s (by norm_num)
  have g1 := imul_py (-242825450991/10000000000) (-237460161469/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-261567193/1000000000) (-2432313677/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-245441122921/10000000000) (-119946237573/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (662362629/2500000000) (1422026961/5000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (43599802683/2000000000) (223326186331/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-44135347163/2000000000) (-215154959493/10000000000) g3 g4 (by norm_num)
  have hPR2 : (264512669/312500000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (17579403627/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (922899403/1250000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16538824267/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (264512669/312500000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (922899403/1250000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (37/64) (149/256) (114607/8192) (175595/1048576) (264512669/312500000) (922899403/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt197.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt197.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6451762669/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3214866471/5000000000) := imul_px (-6451762669/10000000000) (-3214866471/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1817076207/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-897922021/5000000000) := imul_px (-1817076207/10000000000) (-897922021/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3548237331/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1785133529/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1817076207/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-897922021/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt198.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-40038661/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4976985219/10000000000) := imul_px (-40038661/80000000) (-4976985219/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1732466763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1758314121/10000000000) := imul_nn (1732466763/10000000000) (1758314121/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-728297647/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1406718161/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-21152361/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-37529921/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp141 rp142 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt199.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1902362363/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3837112089/10000000000) := imul_nn (1902362363/5000000000) (3837112089/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2312908631/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2344695179/10000000000) := imul_nn (2312908631/10000000000) (2344695179/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (293516179/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (303799241/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2228299187/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1153582629/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt200.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3412494881/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3380136577/10000000000) := imul_px (-3412494881/10000000000) (-3380136577/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-199579531/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1964486587/10000000000) := imul_px (-199579531/1000000000) (-1964486587/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1064365449/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-949742649/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (232503877/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (342678671/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp147 rp148 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt201.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt201.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3516771137/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (141714241/400000000) := imul_nn (3516771137/10000000000) (141714241/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-23417097/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-211040741/10000000000) := imul_px (-23417097/1000000000) (-211040741/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (306550711/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (81034793/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1667093/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (13163793/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp150 rp151 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12743191/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-799810171/5000000000) := imul_px (-12743191/78125000) (-799810171/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2785842661/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2818239767/10000000000) := imul_nn (2785842661/10000000000) (2818239767/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (20531931/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (496746517/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (174010973/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2949877697/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2056316303/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-50607131/250000000) := imul_px (-2056316303/10000000000) (-50607131/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1103131389/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-543517521/2500000000) := imul_px (-1103131389/5000000000) (-543517521/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1235039063/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-515396103/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (57791279/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (775807613/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt204.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt204.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (542628677/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1101054913/5000000000) := imul_nn (542628677/2500000000) (1101054913/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-439439399/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1726711327/10000000000) := imul_px (-439439399/2500000000) (-1726711327/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (187095129/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (58565881/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-589922403/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-475451857/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt205.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (907191817/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (461325947/2500000000) := imul_nn (907191817/5000000000) (461325947/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (468341907/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (952183859/5000000000) := imul_nn (468341907/2500000000) (952183859/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2749859279/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (94269419/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (346761411/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (238366001/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-672459853/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-657722373/5000000000) := imul_px (-672459853/5000000000) (-657722373/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2087804617/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (84731087/400000000) := imul_nn (2087804617/10000000000) (84731087/400000000) hp11 hs11 (by norm_num)
  have hS11 : (1404939573/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (850588331/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2781327439/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3071741179/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt207.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2327080963/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2300304849/10000000000) := imul_px (-2327080963/10000000000) (-2300304849/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-50675081/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-481851069/10000000000) := imul_px (-50675081/1000000000) (-481851069/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-92214139/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-599128187/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2274576629/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (258989011/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp168 rp169 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt208.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-27475719/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-65659411/1250000000) := imul_px (-27475719/500000000) (-65659411/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-551753977/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1090198253/5000000000) := imul_px (-551753977/2500000000) (-1090198253/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-147165577/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-44976139/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (67560721/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (102373401/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp171 rp172 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt209.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1532559181/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (390533941/2500000000) := imul_nn (1532559181/10000000000) (390533941/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-152695789/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-748713881/5000000000) := imul_px (-152695789/1000000000) (-748713881/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (60903411/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (437732289/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1459397169/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-543967079/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp174 rp175 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt210.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt210.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (507015957/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1026655423/5000000000) := imul_nn (507015957/2500000000) (1026655423/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (3840147/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (406963463/10000000000) := imul_nn (3840147/100000000) (406963463/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2088967239/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (498208627/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1075382469/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-136194139/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp177 rp178 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt211.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt211.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (226330299/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (465867519/5000000000) := imul_nn (226330299/2500000000) (465867519/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (110331029/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1793082049/10000000000) := imul_nn (110331029/625000000) (1793082049/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (598857687/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3422778173/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (137982799/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (556055677/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt212.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt212.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt212.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt212.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-714512907/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-689356091/10000000000) := imul_px (-714512907/10000000000) (-689356091/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1787796931/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1814526551/10000000000) := imul_nn (1787796931/10000000000) (1814526551/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (284971941/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1366711041/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1238855463/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (585327581/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp183 rp184 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt213.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt213.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt213.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt213.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1736135653/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-854795517/5000000000) := imul_px (-1736135653/10000000000) (-854795517/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (714761379/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (739730757/10000000000) := imul_nn (714761379/10000000000) (739730757/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (4349119/80000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (127978881/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (638494461/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1833184331/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp186 rp187 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt214.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt214.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt214.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt214.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-342216839/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1685072019/10000000000) := imul_px (-342216839/2000000000) (-1685072019/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-322793619/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-620980077/10000000000) := imul_px (-322793619/5000000000) (-620980077/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-7296527/62500000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-661240971/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2546885067/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (609077717/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt215.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt215.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt215.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt215.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-850159549/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-51536933/625000000) := imul_px (-850159549/10000000000) (-51536933/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1560455741/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-766900019/5000000000) := imul_px (-1560455741/10000000000) (-766900019/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2017603869/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1485831899/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (493214663/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1511588547/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp192 rp193 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt216.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt216.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt216.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt216.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (19158999/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (327849403/10000000000) := imul_nn (19158999/625000000) (327849403/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-105754683/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-417189181/2500000000) := imul_px (-105754683/625000000) (-417189181/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-342211977/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-36186953/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-352822801/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-157168177/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp195 rp196 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt217.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt217.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt217.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt217.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1223257257/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (250008669/2000000000) := imul_nn (1223257257/10000000000) (250008669/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-225512481/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-275238997/2500000000) := imul_px (-225512481/2000000000) (-275238997/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-121950657/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (92060849/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1833208007/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-251624833/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp219 rp220 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt218.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt218.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt218.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt218.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (400325669/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1622972889/10000000000) := imul_nn (400325669/2500000000) (1622972889/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-189847727/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-170639803/10000000000) := imul_px (-189847727/10000000000) (-170639803/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (69593753/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (857516869/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1011527867/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-22324437/156250000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-723529859/10000000000) (-465408223/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-884670147/312500000) (-19988568369/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (9207490387/2500000000) (37328376447/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1559397397/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3374879971/2000000000) := iadd (1559397397/2000000000) (3374879971/2000000000) (iadd (-29032974563/10000000000) (-1278373537/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7788995361/5000000000) (11999583589/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (597178689/10000000000) (426738319/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-4366497721/10000000000) (-3924715469/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18649229553/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (2776848621/1000000000) := isub (18649229553/10000000000) (2776848621/1000000000) (isub (3681128521/2500000000) (23401988489/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-85586461/1250000000) (-669294477/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2656616741/10000000000) (-2387270007/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-3341308429/10000000000) (-764141121/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22402404271/10000000000) (22710922139/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (14264421/2000000000) (8009201/1000000000) hM hi23 (by norm_num)
  have hYI := isub (22322312261/10000000000) (11319800017/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960610175729/10000000000) (-489912201203/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (5464887619/2500000000) (11478967667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-318201716111/10000000000) (-78449771879/2500000000) hw hr23 (by norm_num)
  have g2 := imul_px (-27240699/625000000) (-186505469/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-63727513459/2000000000) (-157086049227/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3500375667/10000000000) (465751333/1250000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (167197043/50000000) (1861086927/500000000) hw hi23 (by norm_num)
  have hZI := isub (-33721362873/10000000000) (-1857087371/625000000) g3 g4 (by norm_num)
  have hPR2 : (8170785287/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (8703374683/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1441450137/2000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (8249836421/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8170785287/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1441450137/2000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (37/64) (149/256) (57317/4096) (2738239/16777216) (8170785287/10000000000) (1441450137/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp221 rp222 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt134.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt134.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt134.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt134.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6437959503/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3207859003/5000000000) := imul_px (-6437959503/10000000000) (-3207859003/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-90006459/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-222240657/1250000000) := imul_px (-90006459/500000000) (-222240657/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3562040497/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1792140997/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-90006459/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-222240657/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp223 rp224 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt137.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt137.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt137.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt137.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2488903833/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4949327237/10000000000) := imul_px (-2488903833/5000000000) (-4949327237/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (435247767/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1768796097/10000000000) := imul_nn (435247767/2500000000) (1768796097/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1415767169/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1365045243/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-924033/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9129159/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp225 rp226 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt140.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt140.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt140.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt140.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3795746609/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3827347533/10000000000) := imul_nn (3795746609/10000000000) (3827347533/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (71322979/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2312945851/10000000000) := imul_nn (71322979/312500000) (2312945851/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (29749743/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (246230229/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (69474913/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (575954173/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp227 rp228 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt143.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt143.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt143.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt143.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1700740007/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1684810023/5000000000) := imul_px (-1700740007/5000000000) (-1684810023/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1964876879/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1934272611/10000000000) := imul_px (-1964876879/10000000000) (-1934272611/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-510750287/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-226829439/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (258320337/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (369544081/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp229 rp230 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt146.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt146.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt146.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt146.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1745420967/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (879209409/2500000000) := imul_nn (1745420967/5000000000) (879209409/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-63243873/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-4603971/200000000) := imul_px (-63243873/2500000000) (-4603971/200000000) hp6 hs6 (by norm_num)
  have hS6 : (30866767/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (65237997/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1068969/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (139345531/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp231 rp232 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt149.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt149.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt149.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt149.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-80043817/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-314007901/2000000000) := imul_px (-80043817/500000000) (-314007901/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (110999731/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (701722919/2500000000) := imul_nn (110999731/400000000) (701722919/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (43423251/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8315843/80000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (69508453/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2946237207/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2054534323/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2022661579/10000000000) := imul_px (-2054534323/10000000000) (-2022661579/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2174562409/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2142564621/10000000000) := imul_px (-2174562409/10000000000) (-2142564621/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1186069303/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-245795301/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (605775711/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (401836293/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp235 rp236 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt155.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt155.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt155.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt155.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (534822687/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2170546479/10000000000) := imul_nn (534822687/2500000000) (2170546479/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1758538607/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1727809799/10000000000) := imul_px (-1758538607/10000000000) (-1727809799/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (190644289/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (47494611/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-72047681/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-924137213/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp237 rp238 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt158.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt158.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt158.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt158.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (56605817/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1842856879/10000000000) := imul_nn (56605817/312500000) (1842856879/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1842873853/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (937186821/5000000000) := imul_nn (1842873853/10000000000) (937186821/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2764607589/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1515111077/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (690110957/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (950236429/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp239 rp240 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt161.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt161.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt161.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt161.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-657930439/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-160883369/1250000000) := imul_px (-657930439/5000000000) (-160883369/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1039346741/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2108636571/10000000000) := imul_nn (1039346741/5000000000) (2108636571/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1448746711/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (871577601/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2768804439/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3058873/10000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp241 rp242 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt164.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt164.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt164.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt164.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2308244839/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-285243707/1250000000) := imul_px (-2308244839/10000000000) (-285243707/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-241810349/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-459597941/10000000000) := imul_px (-241810349/5000000000) (-459597941/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-53718633/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-269397227/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2285183741/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2599275059/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp243 rp244 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt167.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt167.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt167.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt167.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-281086233/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-268960613/5000000000) := imul_px (-281086233/5000000000) (-268960613/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1090296209/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2154099813/10000000000) := imul_px (-1090296209/5000000000) (-2154099813/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-710835297/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-6729473/62500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (104591323/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (222587623/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp245 rp246 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt170.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt170.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt170.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt170.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (375943287/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1532756329/10000000000) := imul_nn (375943287/2500000000) (1532756329/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-381142637/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-747799827/5000000000) := imul_px (-381142637/2500000000) (-747799827/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (41051277/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (456040649/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-56799169/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-131303051/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp247 rp248 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt173.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt173.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt173.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt173.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (402059323/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1017608029/5000000000) := imul_nn (402059323/2000000000) (1017608029/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (36111167/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (192023287/5000000000) := imul_nn (36111167/1000000000) (192023287/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2092399169/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2491256707/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-211773511/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-333188917/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp249 rp250 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt176.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt176.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt176.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt176.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (455782751/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (938281103/10000000000) := imul_nn (455782751/5000000000) (938281103/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (347523537/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (110338817/625000000) := imul_nn (347523537/2000000000) (110338817/625000000) hp16 hs16 (by norm_num)
  have hS16 : (3003964671/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (342953781/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (67875013/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (549521619/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp251 rp252 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt179.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt179.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt179.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt179.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-344961421/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-133076627/2000000000) := imul_px (-344961421/5000000000) (-133076627/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1774568833/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1800832387/10000000000) := imul_nn (1774568833/10000000000) (1800832387/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2314041829/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (110566187/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2453318963/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4639801/16000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp253 rp254 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt182.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt182.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt182.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt182.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-68399527/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-210445743/1250000000) := imul_px (-68399527/400000000) (-210445743/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (180585019/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (373684287/5000000000) := imul_nn (180585019/2500000000) (373684287/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (302026827/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1080588731/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3175659039/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3647244199/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp255 rp256 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt185.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt185.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt185.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt185.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1697173191/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-835807133/5000000000) := imul_px (-1697173191/10000000000) (-835807133/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-155614179/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-598425581/10000000000) := imul_px (-155614179/2500000000) (-598425581/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1093119537/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-118205107/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2553202323/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1524409309/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp257 rp258 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt188.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt188.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt188.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt188.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-855042227/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-830008223/10000000000) := imul_px (-855042227/10000000000) (-830008223/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1534083657/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-753932457/5000000000) := imul_px (-1534083657/10000000000) (-753932457/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-487040441/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-710516879/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (509559333/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (192619213/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp259 rp260 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt191.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt191.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt191.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt191.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (28696121/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (307468519/10000000000) := imul_nn (28696121/1000000000) (307468519/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-20936879/125000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1652110911/10000000000) := imul_px (-20936879/125000000) (-1652110911/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-830600277/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1113565239/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-327915827/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-111157207/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (230542803/5000000000) (2169781/31250000) hM hS21 (by norm_num)
  have e2 := imul_px (-9175158493/10000000000) (-777367723/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (602618541/1000000000) (6456838899/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-2687887477/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (5596433373/10000000000) := iadd (-2687887477/10000000000) (5596433373/10000000000) (iadd (-8714072887/10000000000) (-430202763/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2905047789/1250000000) (-7787616277/5000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (46026031/10000000000) (274117137/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-439674459/125000000) (-34694329131/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5589914841/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (3910539627/2000000000) := isub (5589914841/5000000000) (3910539627/2000000000) (isub (-23514499449/10000000000) (-3124251717/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-128512233/10000000000) (-29704969/2500000000) hM hr21 (by norm_num)
  have u2 := imul_px (-11716371541/5000000000) (-11553885997/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-4712251063/2000000000) (-2322659187/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4013673759/10000000000) (4301519111/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (342038587/5000000000) (175019223/2500000000) hM hi21 (by norm_num)
  have hYI := isub (3313596867/10000000000) (3617441937/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1959681458623/10000000000) (-391744060993/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11473560333/5000000000) (6011376381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-3012701779/500000000) (-14051918719/2500000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2013751359/5000000000) (-1895559421/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-32140769149/5000000000) (-29999396859/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (658493351/10000000000) (369661799/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (161801159371/5000000000) (164118454311/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-327578415271/10000000000) (-40357874393/1250000000) g3 g4 (by norm_num)
  have hPR2 : (2167580747/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (856948529/500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4035597183/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (16614697341/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2167580747/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4035597183/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (149/256) (75/128) (114607/8192) (1425993/8388608) (2167580747/2500000000) (4035597183/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp221 rp222 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt197.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt197.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6434317339/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6412347651/10000000000) := imul_px (-6434317339/10000000000) (-6412347651/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1812162899/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1790988277/10000000000) := imul_px (-1812162899/10000000000) (-1790988277/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3565682661/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3587652349/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1812162899/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1790988277/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp223 rp224 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt198.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4983401057/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3871619/7812500) := imul_px (-4983401057/10000000000) (-3871619/7812500) hp3 hc3 (by norm_num)
  have hi3 : (431261959/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1750784713/10000000000) := imul_nn (431261959/2500000000) (1750784713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-354429599/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1368019971/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-87115063/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10050891/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp225 rp226 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt199.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (946044201/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3816389549/10000000000) := imul_nn (946044201/2500000000) (3816389549/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (115020873/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2332032521/10000000000) := imul_nn (115020873/500000000) (2332032521/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (295807301/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1224184789/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2213302397/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2291828957/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp227 rp228 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt200.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-847777011/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-167947629/500000000) := imul_px (-847777011/2500000000) (-167947629/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1983287233/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-976087377/5000000000) := imul_px (-1983287233/10000000000) (-976087377/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-256162409/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-455291501/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (57503791/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (339654203/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp229 rp230 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt201.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt201.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3492243147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3518145923/10000000000) := imul_nn (3492243147/10000000000) (3518145923/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-46507543/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-209568821/10000000000) := imul_px (-46507543/2000000000) (-209568821/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2467593511/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2607562921/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2522551/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (65042691/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp231 rp232 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1618776877/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-793753627/5000000000) := imul_px (-1618776877/10000000000) (-793753627/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (691186733/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (349612363/1250000000) := imul_nn (691186733/2500000000) (349612363/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (424408317/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1020055667/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2762224381/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1463492143/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2039680909/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-12549431/62500000) := imul_px (-2039680909/10000000000) (-12549431/62500000) hp8 hc8 (by norm_num)
  have hi8 : (-547103583/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2156482059/10000000000) := imul_px (-547103583/2500000000) (-2156482059/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-47634571/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-987853293/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (573810049/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (770502227/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp235 rp236 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt204.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt204.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (134497819/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2183290237/10000000000) := imul_nn (134497819/625000000) (2183290237/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1742735513/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-342390909/2000000000) := imul_px (-1742735513/10000000000) (-342390909/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (961100829/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (74714809/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-146115683/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-470726159/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp237 rp238 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt205.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1798137367/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (114298801/625000000) := imul_nn (1798137367/10000000000) (114298801/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1856593209/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (471828971/2500000000) := imul_nn (1856593209/10000000000) (471828971/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (689809549/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (18901361/62500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (137533549/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (472931783/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp239 rp240 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-333095251/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-651590481/5000000000) := imul_px (-333095251/2500000000) (-651590481/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (413668037/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2098528453/10000000000) := imul_nn (413668037/2000000000) (2098528453/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (178357149/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (860518399/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (275600793/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3044392019/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp241 rp242 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt207.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-230460177/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-569521189/2500000000) := imul_px (-230460177/1000000000) (-569521189/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-501855687/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-238598283/5000000000) := imul_px (-501855687/10000000000) (-238598283/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-438872289/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-278523979/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2254152243/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2567195453/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp243 rp244 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt208.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-34002259/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-520038623/10000000000) := imul_px (-34002259/625000000) (-520038623/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2185013653/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2158659319/10000000000) := imul_px (-2185013653/10000000000) (-2158659319/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-710890361/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1077086581/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6913859/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (204268067/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp245 rp246 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt209.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1516841359/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1546114529/10000000000) := imul_nn (1516841359/10000000000) (1546114529/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-755648719/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-741035123/5000000000) := imul_px (-755648719/5000000000) (-741035123/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (95060637/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (117256987/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-5633433/39062500) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-33547941/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp247 rp248 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt210.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt210.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (501680881/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2031704433/10000000000) := imul_nn (501680881/2500000000) (2031704433/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (23748369/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (402681101/10000000000) := imul_nn (23748369/625000000) (402681101/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2101784161/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2500732381/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-66386559/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-670853011/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp249 rp250 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt211.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt211.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt211.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt211.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (179113809/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (460849173/5000000000) := imul_nn (179113809/2000000000) (460849173/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1746280631/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (221720861/1250000000) := imul_nn (1746280631/10000000000) (221720861/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1498676603/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3422430727/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (684095687/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1102913877/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp251 rp252 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt212.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt212.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt212.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt212.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-176662239/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-136353757/2000000000) := imul_px (-176662239/2500000000) (-136353757/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1768119781/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (358911163/2000000000) := imul_nn (1768119781/10000000000) (358911163/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (9162817/40000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1370330971/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (613053867/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (724367423/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp253 rp254 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt213.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt213.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt213.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt213.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1716643801/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-211299667/1250000000) := imul_px (-1716643801/10000000000) (-211299667/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (706736703/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (73142569/1000000000) := imul_nn (706736703/10000000000) (73142569/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (574060449/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (525132303/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3158952171/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1814447691/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp255 rp256 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt214.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt214.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt214.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt214.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1691516551/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-16658013/100000000) := imul_px (-1691516551/10000000000) (-16658013/100000000) hp19 hc19 (by norm_num)
  have hi19 : (-638204421/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-306939231/5000000000) := imul_px (-638204421/10000000000) (-306939231/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-558728051/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-307768347/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (10082991/40000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (75375423/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp257 rp258 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt215.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt215.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt215.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt215.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-840268661/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-32599913/400000000) := imul_px (-840268661/10000000000) (-32599913/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-771150579/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1515956157/10000000000) := imul_px (-771150579/5000000000) (-1515956157/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1957724763/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1430534519/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3822057/39062500) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1499060763/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp259 rp260 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt216.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt216.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt216.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt216.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (302919927/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (80993379/2500000000) := imul_nn (302919927/10000000000) (80993379/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-209008869/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1649028167/10000000000) := imul_px (-209008869/1250000000) (-1649028167/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-413701209/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1106561003/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-17340609/250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-37491851/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp261 rp262 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt217.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt217.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt217.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt217.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (120857621/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1235040707/10000000000) := imul_nn (120857621/1000000000) (1235040707/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-557014873/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-33991961/312500000) := imul_px (-557014873/5000000000) (-33991961/312500000) hp22 hs22 (by norm_num)
  have hS22 : (-223114313/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (16059963/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-903827053/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-309427539/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-26850251/5000000000) (93254811/5000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-6323810449/2500000000) (-17315704083/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (1329433831/500000000) (13585447777/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (619867161/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (10041701093/10000000000) := iadd (619867161/5000000000) (10041701093/10000000000) (iadd (-12674471149/5000000000) (-17129194461/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1561064829/2500000000) (112366809/625000000) hT hS22 (by norm_num)
  have f2 := imul_nx (512489361/10000000000) (47221433/625000000) hM hI22 (by norm_num)
  have f3 := icmul (-6127163603/2500000000) (-373911571/156250000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (169305383/100000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (5158806799/2000000000) := isub (169305383/100000000) (5158806799/2000000000) (isub (-1749950561/2500000000) (1285379583/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-516208421/10000000000) (-250213043/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-15589072987/10000000000) (-15217643259/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-125822511/78125000) (-3143613869/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8454058453/5000000000) (17282428761/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (450393483/10000000000) (465629621/10000000000) hM hi22 (by norm_num)
  have hYI := isub (3288497457/2000000000) (8416017639/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-980301883519/5000000000) (-1959642396121/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (22952527999/10000000000) (481023407/200000000) hT h2s (by norm_num)
  have g1 := imul_py (-242142546259/10000000000) (-47367543601/2000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-33492149/125000000) (-2496644597/10000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-244821918179/10000000000) (-119667181301/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2773987929/10000000000) (742604361/2500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (213158681289/10000000000) (10920854583/500000000) hw hi22 (by norm_num)
  have hZI := isub (-215643103731/10000000000) (-42037652769/2000000000) g3 g4 (by norm_num)
  have hPR2 : (8171413243/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (8593886121/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3848845361/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16776622687/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8171413243/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3848845361/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (149/256) (75/128) (57317/4096) (2775801/16777216) (8171413243/10000000000) (3848845361/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt263.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt263.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt263.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt263.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6447178377/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-51403669/80000000) := imul_px (-6447178377/10000000000) (-51403669/80000000) hp2 hc2 (by norm_num)
  have hi2 : (-91610737/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1812142237/10000000000) := imul_px (-91610737/500000000) (-1812142237/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3552821623/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (28596331/80000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-91610737/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1812142237/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt264.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt264.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt264.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt264.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5011013009/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-996535459/2000000000) := imul_px (-5011013009/10000000000) (-996535459/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1714667039/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (69679153/400000000) := imul_nn (1714667039/10000000000) (69679153/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-729095693/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-17601699/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-117547701/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-17540853/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp141 rp142 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt265.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt265.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt265.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt265.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1897424859/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3826445233/10000000000) := imul_nn (1897424859/5000000000) (3826445233/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (582580413/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (94432659/400000000) := imul_nn (582580413/2500000000) (94432659/400000000) hp4 hs4 (by norm_num)
  have hS4 : (584164583/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2418309313/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2212773951/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2290653063/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt266.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt266.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt266.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt266.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-425245187/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-842325471/2500000000) := imul_px (-425245187/1250000000) (-842325471/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1007131387/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1982446361/10000000000) := imul_px (-1007131387/5000000000) (-1982446361/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-266325791/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-950992571/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (198511177/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (154103351/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp147 rp148 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt267.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt267.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt267.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt267.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1759031787/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1772024867/5000000000) := imul_nn (1759031787/5000000000) (1772024867/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-213578349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-190262111/10000000000) := imul_px (-213578349/10000000000) (-190262111/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (245276041/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2593057163/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3766793/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (117944591/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp150 rp151 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt268.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt268.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt268.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt268.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-412559849/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1618741967/10000000000) := imul_px (-412559849/2500000000) (-1618741967/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1387367651/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (70178303/250000000) := imul_nn (1387367651/5000000000) (70178303/250000000) hp7 hs7 (by norm_num)
  have hS7 : (401260507/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (243578799/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (275966813/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2925076711/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt269.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt269.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt269.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt269.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2041247259/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1004658053/5000000000) := imul_px (-2041247259/10000000000) (-1004658053/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2220127061/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2187996967/10000000000) := imul_px (-2220127061/10000000000) (-2187996967/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-247745249/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-103500091/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (539541069/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (11516871/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt270.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt270.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt270.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt270.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1091539411/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2214948751/10000000000) := imul_nn (1091539411/5000000000) (2214948751/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1741857237/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1710494283/10000000000) := imul_px (-1741857237/10000000000) (-1710494283/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (944352577/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1179947841/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-150289521/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-973414539/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt271.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt271.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt271.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt271.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1799250199/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (457703757/2500000000) := imul_nn (1799250199/10000000000) (457703757/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (117954949/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (959466221/5000000000) := imul_nn (117954949/625000000) (959466221/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (342950347/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3010762869/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (85620377/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (945517903/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt272.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt272.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt272.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt272.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-680766797/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-665804921/5000000000) := imul_px (-680766797/5000000000) (-665804921/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (519302421/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2107961479/10000000000) := imul_nn (519302421/2500000000) (2107961479/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (691034591/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1679153027/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (27621727/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1526739691/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt273.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt273.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt273.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt273.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-580726241/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2296117513/10000000000) := imul_px (-580726241/2500000000) (-2296117513/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-525757179/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-250609267/5000000000) := imul_px (-525757179/10000000000) (-250609267/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-470417891/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-308482243/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2236415521/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (159516303/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp168 rp169 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt274.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt274.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt274.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt274.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-531551303/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-101357241/2000000000) := imul_px (-531551303/10000000000) (-101357241/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2211423579/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-109237847/500000000) := imul_px (-2211423579/10000000000) (-109237847/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-294477417/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1123750691/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (12495971/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (91875977/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp171 rp172 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt275.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt275.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt275.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt275.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (30912937/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1575509239/10000000000) := imul_nn (30912937/200000000) (1575509239/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-151343171/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1483640091/10000000000) := imul_px (-151343171/1000000000) (-1483640091/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (14651953/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (112939637/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-186054971/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1116136183/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp174 rp175 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt276.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt276.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt276.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt276.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1012248053/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1024885689/5000000000) := imul_nn (1012248053/5000000000) (1024885689/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (402096049/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (424719891/10000000000) := imul_nn (402096049/10000000000) (424719891/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2097755871/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1250764963/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1086343719/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-172854073/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp177 rp178 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt277.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt277.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt277.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt277.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (888752047/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (183042959/2000000000) := imul_nn (888752047/10000000000) (183042959/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (886866597/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (360306671/2000000000) := imul_nn (886866597/5000000000) (360306671/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1493253959/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3416744721/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (27495579/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1110117063/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt278.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt278.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt278.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt278.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-731361141/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-705867247/10000000000) := imul_px (-731361141/10000000000) (-705867247/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (890560447/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (904012659/5000000000) := imul_nn (890560447/5000000000) (904012659/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2255146777/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1355438737/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2468510369/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2918142381/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp183 rp184 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt279.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt279.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt279.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt279.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-435788269/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-858305619/5000000000) := imul_px (-435788269/2500000000) (-858305619/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (139573013/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (180727569/2500000000) := imul_nn (139573013/2000000000) (180727569/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (511993701/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (248566559/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1583187717/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3641052657/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp186 rp187 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt280.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt280.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt280.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt280.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1704828313/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-839399673/5000000000) := imul_px (-1704828313/10000000000) (-839399673/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-165524681/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-127514309/2000000000) := imul_px (-165524681/2500000000) (-127514309/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-298208653/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-68453311/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (250427671/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (375435139/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt281.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt281.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt281.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt281.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-834330661/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-808606293/10000000000) := imul_px (-834330661/10000000000) (-808606293/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-784498127/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1542267537/10000000000) := imul_px (-784498127/5000000000) (-1542267537/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2027165273/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1493139403/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (116910057/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (58448543/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp192 rp193 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt282.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt282.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt282.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt282.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (161973947/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (172434889/5000000000) := imul_nn (161973947/5000000000) (172434889/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1688749609/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-832701679/5000000000) := imul_px (-1688749609/10000000000) (-832701679/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1703217379/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-9186157/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-753469153/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-204189783/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp195 rp196 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt283.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt283.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt283.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt283.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (4938757/40000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1261329869/10000000000) := imul_nn (4938757/40000000) (1261329869/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-5573619/50000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-217663547/2000000000) := imul_px (-5573619/50000000) (-217663547/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-468528129/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (28265061/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1868192953/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-646253759/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp219 rp220 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt284.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt284.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt284.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt284.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (801563851/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1624672043/10000000000) := imul_nn (801563851/5000000000) (1624672043/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-173345907/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-77031793/5000000000) := imul_px (-173345907/10000000000) (-77031793/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (1134599573/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1737732287/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-102076943/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-45205347/312500000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-733105809/10000000000) (-94845433/2000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3571851917/1250000000) (-20242459953/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (18435968573/5000000000) (37367456989/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (7564016001/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (16650769871/10000000000) := iadd (7564016001/10000000000) (16650769871/10000000000) (iadd (-5861584229/2000000000) (-10358343559/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3969228743/2500000000) (24322524629/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (151155379/2500000000) (861274207/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-3986955861/10000000000) (-1771731239/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18559103243/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13852429487/5000000000) := isub (18559103243/10000000000) (13852429487/5000000000) (isub (3003128153/2000000000) (23717903113/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-685408519/10000000000) (-670057281/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-303283921/1250000000) (-269484331/1250000000) hT hi23 (by norm_num)
  have hY := iadd (-3111679887/10000000000) (-2825931929/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4486644067/2000000000) (2842506731/1250000000) hT hr23 (by norm_num)
  have v2 := imul_nx (16098441/2500000000) (14626061/2000000000) hM hi23 (by norm_num)
  have hYI := isub (2236009003/1000000000) (5668915021/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961532701403/10000000000) (-1960571113227/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21864700317/10000000000) (22963342667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-15934236707/500000000) (-62860917267/2000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-398060147/10000000000) (-336855413/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-319082794287/10000000000) (-78660360437/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3505190677/10000000000) (746158017/2000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (30205261631/10000000000) (8500591631/2500000000) hw hi23 (by norm_num)
  have hZI := isub (-30497175847/10000000000) (-13237235773/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1955221221/2500000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (1066662787/625000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7110776187/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (16428891961/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1955221221/2500000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7110776187/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (37/64) (149/256) (114661/8192) (2738239/16777216) (1955221221/2500000000) (7110776187/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (149/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-107/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2801889/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp135 rp136 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt285.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt285.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt285.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt285.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-644301083/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6420690081/10000000000) := imul_px (-644301083/1000000000) (-6420690081/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1848946289/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-456707367/2500000000) := imul_px (-1848946289/10000000000) (-456707367/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (355698917/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3579309919/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1848946289/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-456707367/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4425785/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt286.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt286.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt286.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt286.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5017583917/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4989532463/10000000000) := imul_px (-5017583917/10000000000) (-4989532463/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (847753333/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (861036971/5000000000) := imul_nn (847753333/5000000000) (861036971/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1460594747/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-88138909/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-153439623/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-52377763/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1871725/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp141 rp142 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt287.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt287.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt287.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt287.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1892148011/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3816310793/10000000000) := imul_nn (1892148011/5000000000) (3816310793/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1173352561/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (297235077/1250000000) := imul_nn (1173352561/5000000000) (297235077/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (92948051/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2406088249/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2193265499/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (227312509/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (410939/1048576) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt288.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt288.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt288.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt288.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3392280203/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1679694047/5000000000) := imul_px (-3392280203/10000000000) (-1679694047/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1015481069/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1998762449/10000000000) := imul_px (-1015481069/5000000000) (-1998762449/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-66786183/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-190659969/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (162303361/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (274362641/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5913047/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp147 rp148 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt289.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt289.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt289.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt289.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3519237107/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3545119867/10000000000) := imul_nn (3519237107/10000000000) (3545119867/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-38595701/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-10592303/625000000) := imul_px (-38595701/2000000000) (-10592303/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2450658179/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1295910011/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3834393/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (104885793/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5405629/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp150 rp151 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt290.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt290.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt290.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt290.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-833884973/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1636575533/10000000000) := imul_px (-833884973/5000000000) (-1636575533/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2764392631/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (174788301/625000000) := imul_nn (2764392631/10000000000) (174788301/625000000) hp7 hs7 (by norm_num)
  have hS7 : (782888233/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (955244489/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2733717487/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2901498609/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5001417/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt291.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt291.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt291.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt291.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1013040113/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1994255661/10000000000) := imul_px (-1013040113/5000000000) (-1994255661/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2233886193/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2201823007/10000000000) := imul_px (-2233886193/10000000000) (-2201823007/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1243191993/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-259752793/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (249915647/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (349837801/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4670041/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt292.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt292.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt292.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt292.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1097763401/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2227667843/10000000000) := imul_nn (1097763401/5000000000) (2227667843/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-862933819/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-423545327/2500000000) := imul_px (-862933819/5000000000) (-423545327/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (952334809/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1188656671/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-153254543/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-497252853/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (549033/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt293.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt293.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt293.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt293.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (178553083/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (908279671/5000000000) := imul_nn (178553083/1000000000) (908279671/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (475189911/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (241491859/1250000000) := imul_nn (475189911/2500000000) (241491859/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2737865639/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3005216013/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6747233/100000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (468714583/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1038811/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp162 rp163 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt294.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt294.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt294.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt294.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1378987107/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1348803107/10000000000) := imul_px (-1378987107/10000000000) (-1348803107/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1032939699/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1048397089/5000000000) := imul_nn (1032939699/5000000000) (1048397089/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (339719633/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (828206453/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1370301349/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (189638959/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (123439/524288) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp165 rp166 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt295.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt295.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt295.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt295.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2318564139/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2291776671/10000000000) := imul_px (-2318564139/10000000000) (-2291776671/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-27236303/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-520552727/10000000000) := imul_px (-27236303/500000000) (-520552727/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-959685607/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-127072753/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1097938319/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2513670617/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3770247/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp168 rp169 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt296.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt296.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt296.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt296.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-127979511/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-243870003/5000000000) := imul_px (-127979511/2500000000) (-243870003/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-276973481/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-136834219/625000000) := imul_px (-276973481/1250000000) (-136834219/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1471603651/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1123103771/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1991121/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (324323113/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3611081/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp171 rp172 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt297.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt297.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt297.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt297.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (779068797/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (793893441/5000000000) := imul_nn (779068797/5000000000) (793893441/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-150029893/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-91922647/625000000) := imul_px (-150029893/1000000000) (-91922647/625000000) hp14 hs14 (by norm_num)
  have hS14 : (86533943/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (464683111/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-76010507/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1146439239/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3468947/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp174 rp175 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt298.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt298.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt298.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt298.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1010332319/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (409235941/2000000000) := imul_nn (1010332319/5000000000) (409235941/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (419629973/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (442964887/10000000000) := imul_nn (419629973/10000000000) (442964887/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2107198581/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (78464463/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1100580167/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-43967147/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3341059/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp177 rp178 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt299.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt299.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt299.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt299.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (871931553/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (89879213/1000000000) := imul_nn (871931553/10000000000) (89879213/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1781932159/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (226239349/1250000000) := imul_nn (1781932159/10000000000) (226239349/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1489565067/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1704827473/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (85168999/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (27661011/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (403153/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp180 rp181 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt300.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt300.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt300.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt300.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-748928977/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-361639979/5000000000) := imul_px (-748928977/10000000000) (-361639979/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (886983111/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1800975527/10000000000) := imul_nn (886983111/5000000000) (1800975527/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2230201157/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (671593747/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1227659107/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2907415967/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (779923/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp183 rp184 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt301.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt301.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt301.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt301.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-437398153/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1723201891/10000000000) := imul_px (-437398153/2500000000) (-1723201891/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (340963853/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (706689489/10000000000) := imul_nn (340963853/5000000000) (706689489/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (96121709/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (963173097/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (19607787/62500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (225881591/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (377881/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp186 rp187 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt302.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt302.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt302.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt302.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1698407179/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-334473841/2000000000) := imul_px (-1698407179/10000000000) (-334473841/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-67854623/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-81762881/1250000000) := imul_px (-67854623/1000000000) (-81762881/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-608899317/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-177299027/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (245869969/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (370000301/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1467065/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2968673/16777216) := rpow_mid 20 (by norm_num) rp189 rp190 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt303.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt303.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt303.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt303.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-25590091/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-793592191/10000000000) := imul_px (-25590091/312500000) (-793592191/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-788411771/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-775166973/5000000000) := imul_px (-788411771/5000000000) (-775166973/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1018340773/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1502788299/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (220469037/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (704834231/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2851981/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1443053/8388608) := rpow_mid 21 (by norm_num) rp192 rp193 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt304.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt304.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt304.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt304.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (169935643/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (90418217/2500000000) := imul_nn (169935643/5000000000) (90418217/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1685543391/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-830959671/5000000000) := imul_px (-1685543391/10000000000) (-830959671/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-84840513/500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1141115431/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-803667243/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-197071/7812500) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (693949/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (175595/1048576) := rpow_mid 22 (by norm_num) rp195 rp196 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt305.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt305.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt305.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt305.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (311497173/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (636243269/5000000000) := imul_nn (311497173/2500000000) (636243269/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-550883841/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1075565341/10000000000) := imul_px (-550883841/5000000000) (-1075565341/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-7044087/156250000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (131371107/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-76217397/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1327816221/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2704901/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2738239/16777216) := rpow_mid 23 (by norm_num) rp219 rp220 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt306.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt306.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt306.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt306.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (401216701/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (325252223/2000000000) := imul_nn (401216701/2500000000) (325252223/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-155984801/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-136734029/10000000000) := imul_px (-155984801/10000000000) (-136734029/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (288511309/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (878816111/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1030709863/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-5858201/40000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2638721/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (333961/2097152) := rpow_mid 24 (by norm_num) rp308 rp309 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt307.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt307.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt307.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt307.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (68603211/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (55901799/400000000) := imul_nn (68603211/500000000) (55901799/400000000) hp24 hc24 (by norm_num)
  have hi24 : (188501919/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (48654599/625000000) := imul_nn (188501919/2500000000) (48654599/625000000) hp24 hs24 (by norm_num)
  have hS24 : (157881841/625000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3155177197/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-26148241/200000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-343038333/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-66554519/500000000) (-1055834811/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-183037687/100000000) (-2400703021/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (205809633/62500000) (167705397/50000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (66473411/50000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (4576486501/2000000000) := iadd (66473411/50000000) (4576486501/2000000000) (iadd (-490871477/250000000) (-2131729379/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35357206583/10000000000) (22086240379/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (143379303/5000000000) (551564459/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (565505757/312500000) (145963797/78125000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (4030569027/2500000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (3223692241/1250000000) := isub (4030569027/2500000000) (3223692241/1250000000) (isub (8701410531/2500000000) (5485715269/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (149/256) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (21/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-589589287/10000000000) (-286739983/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (10553622331/10000000000) (340582193/312500000) hT hi24 (by norm_num)
  have hY := iadd (2491008261/2500000000) (1032515021/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3840875379/2000000000) (391312593/200000000) hT hr24 (by norm_num)
  have v2 := imul_py (-20526159/625000000) (-63030329/2000000000) hM hi24 (by norm_num)
  have hYI := isub (975976427/500000000) (9947024097/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-153465271/625000000) (-483276367/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122653465271/625000000) (-1961493638901/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10934925079/5000000000) (147/64) hT h2s (by norm_num)
  have g1 := imul_py (-27426197449/1000000000) (-269129523969/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (1649003489/10000000000) (894028257/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-272612971001/10000000000) (-53468293491/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3000683889/10000000000) (641997223/2000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-954824827/62500000) (-29579625203/2000000000) hw hi24 (by norm_num)
  have hZI := isub (9431175619/625000000) (31196391687/2000000000) g3 g4 (by norm_num)
  have hPR2 : (7185534279/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (16972146999/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1674801553/2500000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (16571377681/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7185534279/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1674801553/2500000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (37/64) (149/256) (14) (333961/2097152) (7185534279/10000000000) (1674801553/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp221 rp222 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt263.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt263.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt263.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt263.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6429745443/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6408084891/10000000000) := imul_px (-6429745443/10000000000) (-6408084891/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-913630249/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-451810601/2500000000) := imul_px (-913630249/5000000000) (-451810601/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3570254557/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3591915109/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-913630249/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-451810601/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp223 rp224 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt264.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt264.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt264.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt264.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-199582199/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-248067001/500000000) := imul_px (-199582199/400000000) (-248067001/500000000) hp3 hc3 (by norm_num)
  have hi3 : (341464867/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1734519367/10000000000) := imul_nn (341464867/2000000000) (1734519367/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-709650209/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1369424911/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-119936163/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-72723037/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp225 rp226 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt265.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt265.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt265.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt265.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3774355127/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (38057803/100000000) := imul_nn (3774355127/10000000000) (38057803/100000000) hp4 hc4 (by norm_num)
  have hi4 : (57943411/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2348066753/10000000000) := imul_nn (57943411/250000000) (2348066753/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2355054709/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2436355389/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2197800277/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (568835929/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp227 rp228 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt266.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt266.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt266.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt266.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1690320337/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-334818579/1000000000) := imul_px (-1690320337/5000000000) (-334818579/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2001638957/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-197002197/1000000000) := imul_px (-2001638957/10000000000) (-197002197/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-205117193/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-911830401/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4904033/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (152660873/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp229 rp230 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt267.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt267.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt267.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt267.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3493526569/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1759665653/5000000000) := imul_nn (3493526569/10000000000) (1759665653/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2651109/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-94467557/5000000000) := imul_px (-2651109/125000000) (-94467557/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (616985151/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (521500181/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-79637/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14548329/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp231 rp232 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt268.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt268.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt268.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt268.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1637743109/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1606484081/10000000000) := imul_px (-1637743109/10000000000) (-1606484081/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2753723683/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2785875369/10000000000) := imul_nn (2753723683/10000000000) (2785875369/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (166039499/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (125127103/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2737796283/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2902262001/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt269.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt269.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt269.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt269.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-506183443/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-79722437/400000000) := imul_px (-506183443/2500000000) (-79722437/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-440433291/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1085148137/5000000000) := imul_px (-440433291/2000000000) (-1085148137/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1194536277/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-992044101/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (133907457/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (731965727/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp235 rp236 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt270.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt270.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt270.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt270.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1082210921/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1098009719/5000000000) := imul_nn (1082210921/5000000000) (1098009719/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1726971041/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-339175219/2000000000) := imul_px (-1726971041/10000000000) (-339175219/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (193977113/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1203975337/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1191341213/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-30122199/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp237 rp238 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt271.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt271.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt271.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt271.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1783139439/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (181442179/1000000000) := imul_nn (1783139439/10000000000) (181442179/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1870380199/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (950875097/5000000000) := imul_nn (1870380199/10000000000) (950875097/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (688256251/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3018397127/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (339519493/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (468919913/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp239 rp240 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt272.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt272.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt272.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt272.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1348840001/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-164899419/1250000000) := imul_px (-1348840001/10000000000) (-164899419/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (514461007/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2088308931/10000000000) := imul_nn (514461007/2500000000) (2088308931/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1404185003/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (67968071/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1368441507/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3026148757/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp241 rp242 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt273.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt273.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt273.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt273.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2300466111/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-568484467/2500000000) := imul_px (-2300466111/10000000000) (-568484467/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-520678457/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-496376949/10000000000) := imul_px (-520678457/10000000000) (-496376949/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-224070277/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-574736093/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2216204557/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (79055369/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp243 rp244 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt274.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt274.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt274.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt274.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-105250429/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-62716733/1250000000) := imul_px (-105250429/2000000000) (-62716733/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-273672173/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2162976283/10000000000) := imul_px (-273672173/1250000000) (-2162976283/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1422533253/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1076469957/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (26827173/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (14671821/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp245 rp246 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt275.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt275.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt275.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt275.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1529794801/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (311870169/2000000000) := imul_nn (1529794801/10000000000) (311870169/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-748954991/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1468423979/10000000000) := imul_px (-748954991/5000000000) (-1468423979/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (26815387/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (60360111/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1471082809/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-550814227/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp247 rp248 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt276.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt276.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt276.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt276.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2003193343/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (202820221/1000000000) := imul_nn (2003193343/10000000000) (202820221/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (397864993/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (420250683/10000000000) := imul_nn (397864993/10000000000) (420250683/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2110454891/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1255541549/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-134152227/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-681377771/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp249 rp250 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt277.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt277.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt277.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt277.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (43958919/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (45267803/500000000) := imul_nn (43958919/500000000) (45267803/500000000) hp16 hc16 (by norm_num)
  have hi16 : (21932831/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (445531789/2500000000) := imul_nn (21932831/125000000) (445531789/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2989633271/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1708219579/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (85176083/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (220149877/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp251 rp252 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt278.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt278.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt278.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt278.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-723311757/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-174524553/2500000000) := imul_px (-723311757/10000000000) (-174524553/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (220189653/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (894063067/5000000000) := imul_nn (220189653/1250000000) (894063067/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1133160757/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1359170473/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (38170717/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2888875519/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp253 rp254 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt279.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt279.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt279.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt279.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-861791219/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-424334681/2500000000) := imul_px (-861791219/5000000000) (-424334681/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (345015043/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (142958811/2000000000) := imul_nn (345015043/5000000000) (142958811/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (135684769/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (510501111/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1566477987/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1801834787/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp255 rp256 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt280.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt280.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt280.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt280.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-168533221/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1659600361/10000000000) := imul_px (-168533221/1000000000) (-1659600361/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-130905417/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-630280187/10000000000) := imul_px (-130905417/2000000000) (-630280187/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-571296567/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-638598139/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2478428889/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2973389387/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp257 rp258 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt281.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt281.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt281.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt281.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-824623929/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-49949947/625000000) := imul_px (-824623929/10000000000) (-49949947/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1550742309/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-381081287/2500000000) := imul_px (-1550742309/10000000000) (-381081287/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1967217063/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1437797291/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (46384329/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1449064239/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp259 rp260 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt282.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt282.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt282.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt282.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (160059041/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (170396337/5000000000) := imul_nn (160059041/5000000000) (170396337/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-333756989/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-822857223/5000000000) := imul_px (-333756989/2000000000) (-822857223/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1647098981/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1097004617/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-148219673/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-196650207/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp261 rp262 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt283.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt283.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt283.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt283.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1219871001/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (623095887/5000000000) := imul_nn (1219871001/10000000000) (623095887/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-550672613/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-537628089/5000000000) := imul_px (-550672613/5000000000) (-537628089/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-21361399/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (149187157/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1842443591/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-254381277/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1352453/8388608) := rpow_mid 23 (by norm_num) rp310 rp311 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt284.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt284.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt284.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt284.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (791806047/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1604894663/10000000000) := imul_nn (791806047/5000000000) (1604894663/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-171235741/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-152188099/10000000000) := imul_px (-171235741/10000000000) (-152188099/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (578192057/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (87704091/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-503419833/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-356023621/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-366575693/5000000000) (-478815297/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-14092436883/5000000000) (-9963967717/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (18211539081/5000000000) (36912577249/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (750505301/1000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (8252913259/5000000000) := iadd (750505301/1000000000) (8252913259/5000000000) (iadd (-451844143/156250000) (-20406750731/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8090877473/5000000000) (4910272841/2000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (294832061/5000000000) (420827517/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-3938422043/10000000000) (-3500326277/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18840426189/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13950061063/5000000000) := isub (18840426189/10000000000) (13950061063/5000000000) (isub (1917512489/1250000000) (23961700083/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-670795817/10000000000) (-327857191/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2396735999/10000000000) (-133101887/625000000) hT hi23 (by norm_num)
  have hY := iadd (-383441477/1250000000) (-1392672287/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11080065233/5000000000) (22463235713/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (7876923/1250000000) (71571189/10000000000) hM hi23 (by norm_num)
  have hYI := isub (22088559277/10000000000) (22400220329/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245190786589/1250000000) (-245070588067/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (22957935333/10000000000) (962273407/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-314804307851/10000000000) (-310477397717/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-411939/10000000) (-349392453/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-315216246851/10000000000) (-31082679017/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (908911601/2500000000) (3860868639/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (14918730767/5000000000) (33588340823/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-29952694419/10000000000) (-5195318579/2000000000) g3 g4 (by norm_num)
  have hPR2 : (3877818723/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (4228352101/2500000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (941473971/1250000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (8380862199/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3877818723/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (941473971/1250000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (149/256) (75/128) (114661/8192) (1352453/8388608) (3877818723/5000000000) (941473971/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (149/256) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-107/256) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11207561/16777216) := rpow_mid 2 (by norm_num) rp221 rp222 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt285.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt285.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt285.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt285.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1285117833/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6403329241/10000000000) := imul_px (-1285117833/2000000000) (-6403329241/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-921973403/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-910944961/5000000000) := imul_px (-921973403/5000000000) (-910944961/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (714882167/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3596670759/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-921973403/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-910944961/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8851575/16777216) := rpow_mid 3 (by norm_num) rp223 rp224 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt286.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt286.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt286.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt286.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2498048873/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-621020729/1250000000) := imul_px (-2498048873/5000000000) (-621020729/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (422061503/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1714699721/10000000000) := imul_nn (422061503/2500000000) (1714699721/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1421686911/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1371495073/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-77850397/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-107190201/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7486905/16777216) := rpow_mid 4 (by norm_num) rp225 rp226 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt287.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt287.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt287.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt287.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (940964607/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (237231287/625000000) := imul_nn (940964607/2500000000) (237231287/625000000) hp4 hc4 (by norm_num)
  have hi4 : (583507857/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1182519369/5000000000) := imul_nn (583507857/2500000000) (1182519369/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2342171517/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2424205519/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1089165317/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2257848537/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6575029/16777216) := rpow_mid 5 (by norm_num) rp227 rp228 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt288.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt288.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt288.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt288.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-674204011/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-834583533/2500000000) := imul_px (-674204011/2000000000) (-834583533/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2018233663/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-993117901/5000000000) := imul_px (-2018233663/10000000000) (-993117901/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-514424269/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-914128613/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (160096971/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (54322547/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1478263/4194304) := rpow_mid 6 (by norm_num) rp229 rp230 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt289.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt289.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt289.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt289.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1747345959/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (140815759/400000000) := imul_nn (1747345959/5000000000) (140815759/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-23954069/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-84147409/5000000000) := imul_px (-23954069/1250000000) (-84147409/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (123292169/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1303132681/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-31535581/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (103317917/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2702817/8388608) := rpow_mid 7 (by norm_num) rp231 rp232 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt290.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt290.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt290.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt290.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1655140911/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1624182603/10000000000) := imul_px (-1655140911/10000000000) (-1624182603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (685864833/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1387717861/5000000000) := imul_nn (685864833/2500000000) (1387717861/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (810702469/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (982082759/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2711923751/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2878753639/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2500711/8388608) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt291.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt291.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt291.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt291.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-12560559/62500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-989061159/5000000000) := imul_px (-12560559/62500000) (-989061159/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2215814277/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2184010463/10000000000) := imul_px (-2215814277/10000000000) (-2184010463/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1198986971/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-996039559/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (248054737/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (86842897/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2335023/8388608) := rpow_mid 9 (by norm_num) rp235 rp236 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt292.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt292.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt292.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt292.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (27209543/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (220862983/1000000000) := imul_nn (27209543/125000000) (220862983/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-427779523/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-839851267/5000000000) := imul_px (-427779523/2500000000) (-839851267/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (977776469/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1212590271/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-607504309/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-492479679/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4392269/16777216) := rpow_mid 10 (by norm_num) rp237 rp238 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt293.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt293.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt293.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt293.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (353908583/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1800293749/10000000000) := imul_nn (353908583/2000000000) (1800293749/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1883739953/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (9573181/50000000) := imul_nn (1883739953/10000000000) (9573181/50000000) hp10 hs10 (by norm_num)
  have hS10 : (343414923/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (150644201/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (133746267/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (464838421/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4155249/16777216) := rpow_mid 11 (by norm_num) rp239 rp240 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt294.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt294.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt294.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt294.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-273226159/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-668114163/5000000000) := imul_px (-273226159/2000000000) (-668114163/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1023309687/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1038622871/5000000000) := imul_nn (1023309687/5000000000) (1038622871/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1381188589/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (838327847/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2715350709/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (375865323/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3950053/16777216) := rpow_mid 12 (by norm_num) rp241 rp242 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt295.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt295.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt295.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt295.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1148083609/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1134819479/5000000000) := imul_px (-1148083609/5000000000) (-1134819479/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-269732051/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-515524381/10000000000) := imul_px (-269732051/5000000000) (-515524381/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-914978629/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-18530727/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2175886607/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2491398203/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (942563/4194304) := rpow_mid 13 (by norm_num) rp243 rp244 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt296.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt296.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt296.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt296.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-253407307/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-60359693/1250000000) := imul_px (-253407307/5000000000) (-60359693/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-68553067/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2167521081/10000000000) := imul_px (-68553067/312500000) (-2167521081/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1421793243/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-134482601/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-17811537/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (161938561/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1805543/8388608) := rpow_mid 14 (by norm_num) rp245 rp246 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt297.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt297.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt297.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt297.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (771078721/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1571502569/10000000000) := imul_nn (771078721/5000000000) (1571502569/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-371227973/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-727839157/5000000000) := imul_px (-371227973/2500000000) (-727839157/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (120364199/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (495641761/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1502723429/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-141475149/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (433619/2097152) := rpow_mid 15 (by norm_num) rp247 rp248 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt298.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt298.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt298.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt298.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1999402191/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (506162083/2500000000) := imul_nn (1999402191/10000000000) (506162083/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (25950901/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (109575923/2500000000) := imul_nn (25950901/625000000) (109575923/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (211976639/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2520290093/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1087509013/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-277399/4000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (417633/2097152) := rpow_mid 16 (by norm_num) rp249 rp250 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt299.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt299.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt299.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt299.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (862539077/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (8891103/100000000) := imul_nn (862539077/10000000000) (8891103/100000000) hp16 hc16 (by norm_num)
  have hi16 : (881368563/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (447604577/2500000000) := imul_nn (881368563/5000000000) (447604577/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2982305467/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3409400393/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (675228113/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (137115101/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3225229/16777216) := rpow_mid 17 (by norm_num) rp251 rp252 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt300.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt300.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt300.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt300.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-740686241/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-715319273/10000000000) := imul_px (-740686241/10000000000) (-715319273/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (877220649/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (890576967/5000000000) := imul_nn (877220649/5000000000) (890576967/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1120809613/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (16838007/62500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2429669411/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1439037371/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3119697/16777216) := rpow_mid 18 (by norm_num) rp253 rp254 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt301.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt301.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt301.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt301.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1729949677/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1703855383/10000000000) := imul_px (-1729949677/10000000000) (-1703855383/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (84283957/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (349377691/5000000000) := imul_nn (84283957/1250000000) (349377691/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (511669549/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (990225737/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3103941067/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (894207531/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3023053/16777216) := rpow_mid 19 (by norm_num) rp255 rp256 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt302.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt302.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt302.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt302.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1678984507/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1653243757/10000000000) := imul_px (-1678984507/10000000000) (-1653243757/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-1341573/20000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-323311317/5000000000) := imul_px (-1341573/20000000) (-323311317/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-583657479/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-33150901/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2433154567/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (293020749/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2899995/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2934135/16777216) := rpow_mid 20 (by norm_num) rp257 rp258 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt303.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt303.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt303.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt303.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-404677951/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-19608993/250000000) := imul_px (-404677951/5000000000) (-19608993/250000000) hp20 hc20 (by norm_num)
  have hi20 : (-779239267/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-766148857/5000000000) := imul_px (-779239267/5000000000) (-766148857/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-98833543/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-72368887/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (874676033/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (87369361/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (352283/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1425993/8388608) := rpow_mid 21 (by norm_num) rp259 rp260 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt304.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt304.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt304.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt304.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (335853223/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (178698557/5000000000) := imul_nn (335853223/10000000000) (178698557/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1665616631/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1642271619/10000000000) := imul_px (-1665616631/10000000000) (-1642271619/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1640817637/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-544990313/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-395470299/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-244361843/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1371241/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2775801/16777216) := rpow_mid 22 (by norm_num) rp261 rp262 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt305.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt305.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt305.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt305.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1231034831/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (78575909/625000000) := imul_nn (1231034831/10000000000) (78575909/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-1088544603/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1062656833/10000000000) := imul_px (-1088544603/10000000000) (-1062656833/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-204891403/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (83616959/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1879485201/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-326754669/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2671973/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1352453/8388608) := rpow_mid 23 (by norm_num) rp310 rp311 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt306.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt306.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt306.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt306.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (198166253/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1606464391/10000000000) := imul_nn (198166253/1250000000) (1606464391/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-77042987/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-135069503/10000000000) := imul_px (-77042987/5000000000) (-135069503/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (587773609/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1773698309/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-81342847/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1442088179/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-370675233/5000000000) (-486750019/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-569399929/200000000) (-20184481529/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (4557823819/1250000000) (36948680993/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1812810909/2500000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3255489889/2000000000) := iadd (1812810909/2500000000) (3255489889/2000000000) (iadd (-7302836729/2500000000) (-5167807887/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16453786567/10000000000) (12415888163/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (149278659/2500000000) (849969203/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1771988701/5000000000) (-3106598569/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18710415933/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (6944659773/2500000000) := isub (18710415933/10000000000) (6944659773/2500000000) (isub (3900954341/2500000000) (2423466169/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (149/256) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (21/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-335725957/5000000000) (-656425713/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-539300909/2500000000) (-945263933/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-56573111/200000000) (-2546953579/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22189395249/10000000000) (11245250737/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (3495451/625000000) (32201561/5000000000) hM hi23 (by norm_num)
  have hYI := isub (22124992127/10000000000) (11217287129/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-489807129/2000000000) (-301246643/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392489807129/2000000000) (-196148723021/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11481671333/5000000000) (77/32) hT h2s (by norm_num)
  have g1 := imul_py (-78815112373/2500000000) (-155480229887/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-593231/16000000) (-38770591/1250000000) hwi hi23 (by norm_num)
  have hZ := iadd (-315631218867/10000000000) (-155635312251/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3640447657/10000000000) (3865554941/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (6623427633/2500000000) (30238587109/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-6649534863/2500000000) (-22628155591/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1845282263/2500000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (16563985103/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7396758733/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (16634156959/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1845282263/2500000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7396758733/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (149/256) (75/128) (14) (1352453/8388608) (1845282263/2500000000) (7396758733/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

end RB2_H_c85
end EM

#print axioms EM.RB2_H_c85.tile0
#print axioms EM.RB2_H_c85.tile1
#print axioms EM.RB2_H_c85.tile2
#print axioms EM.RB2_H_c85.tile3
#print axioms EM.RB2_H_c85.tile4
#print axioms EM.RB2_H_c85.tile5
#print axioms EM.RB2_H_c85.tile6
#print axioms EM.RB2_H_c85.tile7
#print axioms EM.RB2_H_c85.tile8
#print axioms EM.RB2_H_c85.tile9
