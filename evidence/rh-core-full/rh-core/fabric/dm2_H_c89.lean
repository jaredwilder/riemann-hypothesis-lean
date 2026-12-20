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
namespace RB2_H_c89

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

theorem rp1 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (153/256) 153 256 (11086829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 152 256 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9408404443/10000000000) ≤ Real.cos (2863/1024) ∧ Real.cos (2863/1024) ≤ (-4704202221/5000000000)) ∧ ((1694249527/5000000000) ≤ Real.sin (2863/1024) ∧ Real.sin (2863/1024) ≤ (677699811/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (153/256) 153 256 (4350461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 152 256 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (153/256) 153 256 (7326471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 152 256 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8704614401/10000000000) ≤ Real.cos (117/32) ∧ Real.cos (117/32) ≤ (-340024/390625)) ∧ ((-4922366113/10000000000) ≤ Real.sin (117/32) ∧ Real.sin (117/32) ≤ (-153823941/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (153/256) 153 256 (1602935/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 152 256 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9969891651/10000000000) ≤ Real.cos (12709/2048) ∧ Real.cos (12709/2048) ≤ (2492472913/2500000000)) ∧ ((-775409861/10000000000) ≤ Real.sin (12709/2048) ∧ Real.sin (12709/2048) ≤ (-38770493/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (153/256) 153 256 (718725/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 152 256 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (153/256) 153 256 (5243745/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 152 256 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-867541801/1250000000) ≤ Real.cos (505/128) ∧ Real.cos (505/128) ≤ (-6940334407/10000000000)) ∧ ((-3599713819/5000000000) ≤ Real.sin (505/128) ∧ Real.sin (505/128) ≤ (-7199427637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (153/256) 153 256 (2420763/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 152 256 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((770672723/1000000000) ≤ Real.cos (11453/2048) ∧ Real.cos (11453/2048) ≤ (7706727231/10000000000)) ∧ ((-6372311621/10000000000) ≤ Real.sin (11453/2048) ∧ Real.sin (11453/2048) ≤ (-318615581/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (153/256) 153 256 (282027/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 152 256 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1418691763/2000000000) ≤ Real.cos (801/1024) ∧ Real.cos (801/1024) ≤ (55417647/78125000)) ∧ ((88107571/125000000) ≤ Real.sin (801/1024) ∧ Real.sin (801/1024) ≤ (7048605681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (153/256) 153 256 (529631/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 152 256 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (153/256) 153 256 (500305/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 152 256 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (153/256) 153 256 (949905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 152 256 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2582565597/10000000000) ≤ Real.cos (2279/512) ∧ Real.cos (2279/512) ≤ (-645641399/2500000000)) ∧ ((-2415190921/2500000000) ≤ Real.sin (2279/512) ∧ Real.sin (2279/512) ≤ (-9660763683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (153/256) 153 256 (3622133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 152 256 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3498279261/5000000000) ≤ Real.cos (5619/1024) ∧ Real.cos (5619/1024) ≤ (6996558523/10000000000)) ∧ ((-7144800127/10000000000) ≤ Real.sin (5619/1024) ∧ Real.sin (5619/1024) ≤ (-3572400063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (153/256) 153 256 (1732603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 152 256 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2464406633/2500000000) ≤ Real.cos (173/1024) ∧ Real.cos (173/1024) ≤ (9857626533/10000000000)) ∧ ((6568077/39062500) ≤ Real.sin (173/1024) ∧ Real.sin (173/1024) ≤ (1681427713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (153/256) 153 256 (3325227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 152 256 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (153/256) 153 256 (3199409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 152 256 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (153/256) 153 256 (385695/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 152 256 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (153/256) 153 256 (1490967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 152 256 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9450604927/10000000000) ≤ Real.cos (1779/512) ∧ Real.cos (1779/512) ≤ (-4725302463/5000000000)) ∧ ((-1634477479/5000000000) ≤ Real.sin (1779/512) ∧ Real.sin (1779/512) ≤ (-3268954957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (153/256) 153 256 (2887117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 152 256 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-310818231/625000000) ≤ Real.cos (8585/2048) ∧ Real.cos (8585/2048) ≤ (-994618339/2000000000)) ∧ ((-8675733917/10000000000) ≤ Real.sin (8585/2048) ∧ Real.sin (8585/2048) ≤ (-2168933479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (153/256) 153 256 (2799953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (708229/4194304) :=
  rpow_hi 20 (by norm_num) (19/32) 152 256 (708229/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1609315737/10000000000) ≤ Real.cos (4991/1024) ∧ Real.cos (4991/1024) ≤ (804657869/5000000000)) ∧ ((-9869655661/10000000000) ≤ Real.sin (4991/1024) ∧ Real.sin (4991/1024) ≤ (-493482783/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (153/256) 153 256 (1359743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1376013/8388608) :=
  rpow_hi 21 (by norm_num) (19/32) 152 256 (1376013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (153/256) 153 256 (1322459/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (669263/4194304) :=
  rpow_hi 22 (by norm_num) (19/32) 152 256 (669263/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((99060431/100000000) ≤ Real.cos (12587/2048) ∧ Real.cos (12587/2048) ≤ (9906043101/10000000000)) ∧ ((-1367592813/10000000000) ≤ Real.sin (12587/2048) ∧ Real.sin (12587/2048) ≤ (-341898203/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (321947/2097152) ≤ (((23:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (153/256) 153 256 (321947/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (325915/2097152) :=
  rpow_hi 23 (by norm_num) (19/32) 152 256 (325915/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2510889/16777216) ≤ (((24:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (153/256) 153 256 (2510889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (635565/4194304) :=
  rpow_hi 24 (by norm_num) (19/32) 152 256 (635565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 154 256 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((2:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (5543417/8388608) :=
  rpow_hi 2 (by norm_num) (153/256) 153 256 (5543417/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 154 256 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (8700927/16777216) :=
  rpow_hi 3 (by norm_num) (153/256) 153 256 (8700927/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 154 256 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((4:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1831619/4194304) :=
  rpow_hi 4 (by norm_num) (153/256) 153 256 (1831619/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 154 256 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((5:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (6411745/16777216) :=
  rpow_hi 5 (by norm_num) (153/256) 153 256 (6411745/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 154 256 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((6:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (5749805/16777216) :=
  rpow_hi 6 (by norm_num) (153/256) 153 256 (5749805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 154 256 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((7:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2621875/8388608) :=
  rpow_hi 7 (by norm_num) (153/256) 153 256 (2621875/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 154 256 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((8:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4841531/16777216) :=
  rpow_hi 8 (by norm_num) (153/256) 153 256 (4841531/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 154 256 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((9:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4512437/16777216) :=
  rpow_hi 9 (by norm_num) (153/256) 153 256 (4512437/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 154 256 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((10:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4237053/16777216) :=
  rpow_hi 10 (by norm_num) (153/256) 153 256 (4237053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 154 256 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (4002445/16777216) :=
  rpow_hi 11 (by norm_num) (153/256) 153 256 (4002445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 154 256 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((12:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3799625/16777216) :=
  rpow_hi 12 (by norm_num) (153/256) 153 256 (3799625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 154 256 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((13:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1811069/8388608) :=
  rpow_hi 13 (by norm_num) (153/256) 153 256 (1811069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 154 256 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((14:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3465211/16777216) :=
  rpow_hi 14 (by norm_num) (153/256) 153 256 (3465211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 154 256 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((15:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (207827/1048576) :=
  rpow_hi 15 (by norm_num) (153/256) 153 256 (207827/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 154 256 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((16:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1599707/8388608) :=
  rpow_hi 16 (by norm_num) (153/256) 153 256 (1599707/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 154 256 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((17:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (3085565/16777216) :=
  rpow_hi 17 (by norm_num) (153/256) 153 256 (3085565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (77/128) 154 256 (368557/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((18:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2981939/16777216) :=
  rpow_hi 18 (by norm_num) (153/256) 153 256 (2981939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (77/128) 154 256 (2854101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((19:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1443561/8388608) :=
  rpow_hi 19 (by norm_num) (153/256) 153 256 (1443561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (77/128) 154 256 (2767379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((20:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1399979/8388608) :=
  rpow_hi 20 (by norm_num) (153/256) 153 256 (1399979/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (77/128) 154 256 (335917/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((21:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2719491/16777216) :=
  rpow_hi 21 (by norm_num) (153/256) 153 256 (2719491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (1306587/8388608) ≤ (((22:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (77/128) 154 256 (1306587/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((22:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2644923/16777216) :=
  rpow_hi 22 (by norm_num) (153/256) 153 256 (2644923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1272111/8388608) ≤ (((23:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (77/128) 154 256 (1272111/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((23:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (2575581/16777216) :=
  rpow_hi 23 (by norm_num) (153/256) 153 256 (2575581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (155/256) 155 256 (11026953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 154 256 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (155/256) 155 256 (4313281/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 154 256 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (155/256) 155 256 (3623775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 154 256 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (155/256) 155 256 (3165813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 154 256 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (155/256) 155 256 (2834937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 154 256 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (155/256) 155 256 (2582315/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 154 256 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (155/256) 155 256 (1190877/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 154 256 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (155/256) 155 256 (4435633/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 154 256 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (155/256) 155 256 (4161509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 154 256 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (155/256) 155 256 (3928157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 154 256 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (155/256) 155 256 (465821/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 154 256 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (155/256) 155 256 (3550273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 154 256 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (155/256) 155 256 (3394493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 154 256 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (155/256) 155 256 (3255615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 154 256 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (155/256) 155 256 (782713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((16:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1582475/8388608) :=
  rpow_hi 16 (by norm_num) (77/128) 154 256 (1582475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (155/256) 155 256 (3018013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((17:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3051605/16777216) :=
  rpow_hi 17 (by norm_num) (77/128) 154 256 (3051605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (155/256) 155 256 (1457677/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((18:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2948461/16777216) :=
  rpow_hi 18 (by norm_num) (77/128) 154 256 (2948461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (155/256) 155 256 (1410731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((19:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1427053/8388608) :=
  rpow_hi 19 (by norm_num) (77/128) 154 256 (1427053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-1286441923/2500000000) ≤ Real.cos (267/64) ∧ Real.cos (267/64) ≤ (-5145767691/10000000000)) ∧ ((-8574443123/10000000000) ≤ Real.sin (267/64) ∧ Real.sin (267/64) ≤ (-4287221561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (155/256) 155 256 (170949/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((20:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (345923/2097152) :=
  rpow_hi 20 (by norm_num) (77/128) 154 256 (345923/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((705710287/5000000000) ≤ Real.cos (9941/2048) ∧ Real.cos (9941/2048) ≤ (56456823/400000000)) ∧ ((-9899893533/10000000000) ≤ Real.sin (9941/2048) ∧ Real.sin (9941/2048) ≤ (-2474973383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (155/256) 155 256 (1327783/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((21:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2687341/16777216) :=
  rpow_hi 21 (by norm_num) (77/128) 154 256 (2687341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 156 256 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((2:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5513479/8388608) :=
  rpow_hi 2 (by norm_num) (155/256) 155 256 (5513479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 156 256 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((3:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (8626567/16777216) :=
  rpow_hi 3 (by norm_num) (155/256) 155 256 (8626567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 156 256 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((4:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (7247555/16777216) :=
  rpow_hi 4 (by norm_num) (155/256) 155 256 (7247555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 156 256 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((5:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (6331631/16777216) :=
  rpow_hi 5 (by norm_num) (155/256) 155 256 (6331631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 156 256 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((6:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5669879/16777216) :=
  rpow_hi 6 (by norm_num) (155/256) 155 256 (5669879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 156 256 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((7:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5164635/16777216) :=
  rpow_hi 7 (by norm_num) (155/256) 155 256 (5164635/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 156 256 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((8:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (4763513/16777216) :=
  rpow_hi 8 (by norm_num) (155/256) 155 256 (4763513/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 156 256 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((9:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2217819/8388608) :=
  rpow_hi 9 (by norm_num) (155/256) 155 256 (2217819/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 156 256 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((10:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2080757/8388608) :=
  rpow_hi 10 (by norm_num) (155/256) 155 256 (2080757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 156 256 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((11:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1964081/8388608) :=
  rpow_hi 11 (by norm_num) (155/256) 155 256 (1964081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 156 256 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((12:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (3726573/16777216) :=
  rpow_hi 12 (by norm_num) (155/256) 155 256 (3726573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 156 256 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((13:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1775139/8388608) :=
  rpow_hi 13 (by norm_num) (155/256) 155 256 (1775139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 156 256 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((14:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1697249/8388608) :=
  rpow_hi 14 (by norm_num) (155/256) 155 256 (1697249/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 156 256 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((15:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (813905/4194304) :=
  rpow_hi 15 (by norm_num) (155/256) 155 256 (813905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 156 256 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((16:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (3130857/16777216) :=
  rpow_hi 16 (by norm_num) (155/256) 155 256 (3130857/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 156 256 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((17:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1509009/8388608) :=
  rpow_hi 17 (by norm_num) (155/256) 155 256 (1509009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (39/64) 156 256 (2882623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((18:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2915359/16777216) :=
  rpow_hi 18 (by norm_num) (155/256) 155 256 (2915359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (39/64) 156 256 (697299/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((19:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2821467/16777216) :=
  rpow_hi 19 (by norm_num) (155/256) 155 256 (2821467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (39/64) 156 256 (2703363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((20:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2735189/16777216) :=
  rpow_hi 20 (by norm_num) (155/256) 155 256 (2735189/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (2624171/16777216) ≤ (((21:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (39/64) 156 256 (2624171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((21:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2655571/16777216) :=
  rpow_hi 21 (by norm_num) (155/256) 155 256 (2655571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-4815545859/5000000000) ≤ Real.cos (437/128) ∧ Real.cos (437/128) ≤ (-9631091717/10000000000)) ∧ ((-2691109869/10000000000) ≤ Real.sin (437/128) ∧ Real.sin (437/128) ≤ (-672777467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-4716484989/5000000000) ≤ Real.cos (5741/2048) ∧ Real.cos (5741/2048) ≤ (-9432969977/10000000000)) ∧ ((3319499571/10000000000) ≤ Real.sin (5741/2048) ∧ Real.sin (5741/2048) ≤ (829874893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((1710335579/2000000000) ≤ Real.cos (279/512) ∧ Real.cos (279/512) ≤ (1068959737/1250000000)) ∧ ((5183512821/10000000000) ≤ Real.sin (279/512) ∧ Real.sin (279/512) ≤ (2591756411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-2163421049/2500000000) ≤ Real.cos (7509/2048) ∧ Real.cos (7509/2048) ≤ (-1730736839/2000000000)) ∧ ((-1252840519/2500000000) ≤ Real.sin (7509/2048) ∧ Real.sin (7509/2048) ≤ (-200454483/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((9978293707/10000000000) ≤ Real.cos (12733/2048) ∧ Real.cos (12733/2048) ≤ (2494573427/2500000000)) ∧ ((-5268197/80000000) ≤ Real.sin (12733/2048) ∧ Real.sin (12733/2048) ≤ (-41157789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((3898092259/5000000000) ≤ Real.cos (5741/1024) ∧ Real.cos (5741/1024) ≤ (7796184519/10000000000)) ∧ ((-6262547961/10000000000) ≤ Real.sin (5741/1024) ∧ Real.sin (5741/1024) ≤ (-156563699/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-2421833307/10000000000) ≤ Real.cos (4575/1024) ∧ Real.cos (4575/1024) ≤ (-1210916653/5000000000)) ∧ ((-4851152529/5000000000) ≤ Real.sin (4575/1024) ∧ Real.sin (4575/1024) ≤ (-9702305057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((7121063337/10000000000) ≤ Real.cos (5637/1024) ∧ Real.cos (5637/1024) ≤ (3560531669/5000000000)) ∧ ((-7020716271/10000000000) ≤ Real.sin (5637/1024) ∧ Real.sin (5637/1024) ≤ (-702071627/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((2456410533/2500000000) ≤ Real.cos (383/2048) ∧ Real.cos (383/2048) ≤ (9825642133/10000000000)) ∧ ((232404439/1250000000) ≤ Real.sin (383/2048) ∧ Real.sin (383/2048) ≤ (1859235513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-3589959921/10000000000) ≤ Real.cos (3969/2048) ∧ Real.cos (3969/2048) ≤ (-44874499/125000000)) ∧ ((9333391011/10000000000) ≤ Real.sin (3969/2048) ∧ Real.sin (3969/2048) ≤ (2333347753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-2346239927/2500000000) ≤ Real.cos (1789/512) ∧ Real.cos (1789/512) ≤ (-9384959707/10000000000)) ∧ ((-3452901867/10000000000) ≤ Real.sin (1789/512) ∧ Real.sin (1789/512) ≤ (-1726450933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-4802706029/10000000000) ≤ Real.cos (8625/2048) ∧ Real.cos (8625/2048) ≤ (-1200676507/2500000000)) ∧ ((-8771203727/10000000000) ≤ Real.sin (8625/2048) ∧ Real.sin (8625/2048) ≤ (-4385601863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((903282969/5000000000) ≤ Real.cos (10023/2048) ∧ Real.cos (10023/2048) ≤ (1806565939/10000000000)) ∧ ((-1229432793/1250000000) ≤ Real.sin (10023/2048) ∧ Real.sin (10023/2048) ≤ (-9835462343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((443727229/500000000) ≤ Real.cos (981/2048) ∧ Real.cos (981/2048) ≤ (8874544581/10000000000)) ∧ ((1152238541/2500000000) ≤ Real.sin (981/2048) ∧ Real.sin (981/2048) ≤ (921790833/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((2486584493/5000000000) ≤ Real.cos (2151/2048) ∧ Real.cos (2151/2048) ≤ (4973168987/10000000000)) ∧ ((8675689611/10000000000) ≤ Real.sin (2151/2048) ∧ Real.sin (2151/2048) ≤ (2168922403/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (2450371/16777216) ≤ (((25:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (153/256) 153 256 (2450371/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((25:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2481381/16777216) :=
  rpow_hi 25 (by norm_num) (19/32) 152 256 (2481381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((-27832891/1000000000) ≤ Real.cos (1637/1024) ∧ Real.cos (1637/1024) ≤ (-278328909/10000000000)) ∧ ((99961259/100000000) ≤ Real.sin (1637/1024) ∧ Real.sin (1637/1024) ≤ (9996125901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (2393601/16777216) ≤ (((26:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (153/256) 153 256 (2393601/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((26:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (303033/2097152) :=
  rpow_hi 26 (by norm_num) (19/32) 152 256 (303033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (2479911/16777216) ≤ (((24:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (77/128) 154 256 (2479911/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((24:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1255447/8388608) :=
  rpow_hi 24 (by norm_num) (153/256) 153 256 (1255447/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((-9619172593/10000000000) ≤ Real.cos (7001/2048) ∧ Real.cos (7001/2048) ≤ (-601198287/625000000)) ∧ ((-2733407881/10000000000) ≤ Real.sin (7001/2048) ∧ Real.sin (7001/2048) ≤ (-68335197/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-8599352951/10000000000) ≤ Real.cos (7531/2048) ∧ Real.cos (7531/2048) ≤ (-171987059/200000000)) ∧ ((-5104030647/10000000000) ≤ Real.sin (7531/2048) ∧ Real.sin (7531/2048) ≤ (-2552015323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-507877699/1000000000) ≤ Real.cos (1077/512) ∧ Real.cos (1077/512) ≤ (-5078776989/10000000000)) ∧ ((4307145931/5000000000) ≤ Real.sin (1077/512) ∧ Real.sin (1077/512) ≤ (8614291863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((-5444120667/10000000000) ≤ Real.cos (1099/512) ∧ Real.cos (1099/512) ≤ (-2722060333/5000000000)) ∧ ((1048522399/1250000000) ≤ Real.sin (1099/512) ∧ Real.sin (1099/512) ≤ (8388179193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-4876022121/5000000000) ≤ Real.cos (6891/2048) ∧ Real.cos (6891/2048) ≤ (-9752044241/10000000000)) ∧ ((-276632459/1250000000) ≤ Real.sin (6891/2048) ∧ Real.sin (6891/2048) ≤ (-2213059671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((7240000567/10000000000) ≤ Real.cos (11309/2048) ∧ Real.cos (11309/2048) ≤ (905000071/1250000000)) ∧ ((-1379599823/2000000000) ≤ Real.sin (11309/2048) ∧ Real.sin (11309/2048) ≤ (-3448999557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((1958288793/2000000000) ≤ Real.cos (419/2048) ∧ Real.cos (419/2048) ≤ (4895721983/5000000000)) ∧ ((507913937/2500000000) ≤ Real.sin (419/2048) ∧ Real.sin (419/2048) ≤ (2031655749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((500773031/2500000000) ≤ Real.cos (629/128) ∧ Real.cos (629/128) ≤ (16024737/80000000)) ∧ ((-4898663643/5000000000) ≤ Real.sin (629/128) ∧ Real.sin (629/128) ≤ (-1959465457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((7532837443/10000000000) ≤ Real.cos (5699/1024) ∧ Real.cos (5699/1024) ≤ (1883209361/2500000000)) ∧ ((-6576956747/10000000000) ≤ Real.sin (5699/1024) ∧ Real.sin (5699/1024) ≤ (-3288478373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((4977128263/5000000000) ≤ Real.cos (99/16) ∧ Real.cos (99/16) ≤ (9954256527/10000000000)) ∧ ((-477696817/5000000000) ≤ Real.sin (99/16) ∧ Real.sin (99/16) ≤ (-955393633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((4387912809/5000000000) ≤ Real.cos (1/2) ∧ Real.cos (1/2) ≤ (8775825619/10000000000)) ∧ ((2397127693/5000000000) ≤ Real.sin (1/2) ∧ Real.sin (1/2) ≤ (4794255387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-493008673/10000000000) ≤ Real.cos (1659/1024) ∧ Real.cos (1659/1024) ≤ (-15406521/312500000)) ∧ ((624239983/625000000) ≤ Real.sin (1659/1024) ∧ Real.sin (1659/1024) ≤ (9987839729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-1092098687/2000000000) ≤ Real.cos (275/128) ∧ Real.cos (275/128) ≤ (-2730246717/5000000000)) ∧ ((8377530151/10000000000) ≤ Real.sin (275/128) ∧ Real.sin (275/128) ≤ (1047191269/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp269 : (292527/2097152) ≤ (((27:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (153/256) 153 256 (292527/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((27:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2370545/16777216) :=
  rpow_hi 27 (by norm_num) (19/32) 152 256 (2370545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt271 : ((-553248479/625000000) ≤ Real.cos (5443/2048) ∧ Real.cos (5443/2048) ≤ (-8851975663/10000000000)) ∧ ((186086117/400000000) ≤ Real.sin (5443/2048) ∧ Real.sin (5443/2048) ≤ (2326076463/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp272 : (2289899/16777216) ≤ (((28:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (153/256) 153 256 (2289899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((28:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2319905/16777216) :=
  rpow_hi 28 (by norm_num) (19/32) 152 256 (2319905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt274 : ((-1249966391/1250000000) ≤ Real.cos (6449/2048) ∧ Real.cos (6449/2048) ≤ (-9999731127/10000000000)) ∧ ((-3666531/500000000) ≤ Real.sin (6449/2048) ∧ Real.sin (6449/2048) ≤ (-73330619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp275 : (1121187/8388608) ≤ (((29:ℕ)):ℝ)^(-((153/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (153/256) 153 256 (1121187/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((29:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2272069/16777216) :=
  rpow_hi 29 (by norm_num) (19/32) 152 256 (2272069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (1209877/8388608) ≤ (((25:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (77/128) 154 256 (1209877/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((25:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (306297/2097152) :=
  rpow_hi 25 (by norm_num) (153/256) 153 256 (306297/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (2363331/16777216) ≤ (((26:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (77/128) 154 256 (2363331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((26:ℕ)):ℝ)^(-((153/256):ℝ)) ≤ (1196803/8388608) :=
  rpow_hi 26 (by norm_num) (153/256) 153 256 (1196803/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (153/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-103/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-319695207/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3183917883/5000000000) := imul_px (-319695207/500000000) (-3183917883/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1771100483/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-216803149/1250000000) := imul_px (-1771100483/10000000000) (-216803149/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (180304793/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1816082117/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1771100483/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-216803149/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2453538221/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2436295189/5000000000) := imul_px (-2453538221/5000000000) (-2436295189/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (217333049/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1783617077/10000000000) := imul_nn (217333049/1250000000) (1783617077/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-650490291/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-38763317/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-32436091/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9838377/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1872442589/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1893047879/5000000000) := imul_nn (1872442589/5000000000) (1893047879/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (110568747/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1129254247/5000000000) := imul_nn (110568747/500000000) (1129254247/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (610976149/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1272834807/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2178938849/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2307700379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3358041211/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1658116227/5000000000) := imul_px (-3358041211/10000000000) (-1658116227/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-95573549/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-931418891/5000000000) := imul_px (-95573549/500000000) (-931418891/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-182827323/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-19264071/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (267467869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (444862597/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1707597363/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1721208383/5000000000) := imul_nn (1707597363/5000000000) (1721208383/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-28799871/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-61373609/2500000000) := imul_px (-28799871/1000000000) (-61373609/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2501058111/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1335926963/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-20530841/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (199368161/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-77414693/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1500425561/10000000000) := imul_px (-77414693/500000000) (-1500425561/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2721747283/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (690700583/2500000000) := imul_nn (2721747283/10000000000) (690700583/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (952764251/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (234285673/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1350608221/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2962170493/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-254227067/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1988237749/10000000000) := imul_px (-254227067/1250000000) (-1988237749/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2108667447/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1031763771/5000000000) := imul_px (-2108667447/10000000000) (-1031763771/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-216210457/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-102101173/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (118509799/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (898642951/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (128761623/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (105168409/500000000) := imul_nn (128761623/625000000) (105168409/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-872011497/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-849327749/5000000000) := imul_px (-872011497/5000000000) (-849327749/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (979133683/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (321639699/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1151473999/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-800012547/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (888848819/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1821434947/10000000000) := imul_nn (888848819/5000000000) (1821434947/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1766283323/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (181009291/1000000000) := imul_nn (1766283323/10000000000) (181009291/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2756831321/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3107993743/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (153702331/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1010080363/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-31595609/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1219144651/10000000000) := imul_px (-31595609/250000000) (-1219144651/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (253838489/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1034984103/5000000000) := imul_nn (253838489/1250000000) (1034984103/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1493006961/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (472212273/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (661379309/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3080048569/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2249140371/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2220122979/10000000000) := imul_px (-2249140371/10000000000) (-2220122979/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-28234817/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-409979443/10000000000) := imul_px (-28234817/625000000) (-409979443/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-75613341/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-331273887/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (548440041/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1335034563/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-581160477/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-134936179/2500000000) := imul_px (-581160477/10000000000) (-134936179/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-26394147/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2080885297/10000000000) := imul_px (-26394147/125000000) (-2080885297/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1337293887/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-871018603/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (20557101/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (589183829/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (716032093/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (147316187/1000000000) := imul_nn (716032093/5000000000) (147316187/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1503825543/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-292590039/2000000000) := imul_px (-1503825543/10000000000) (-292590039/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (94770299/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (602143267/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1421597139/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-436883183/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1950709811/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (197756681/1000000000) := imul_nn (1950709811/10000000000) (197756681/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (19734591/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (177239113/5000000000) := imul_nn (19734591/625000000) (177239113/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (204548011/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2579710077/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1105843683/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-25964407/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (897836387/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (93911773/1000000000) := imul_nn (897836387/10000000000) (93911773/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (104089563/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1700812331/10000000000) := imul_nn (104089563/625000000) (1700812331/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2943316497/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3518827807/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (22383573/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1181524191/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-162794539/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-122167087/2000000000) := imul_px (-162794539/2500000000) (-122167087/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (861352641/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (877061907/5000000000) := imul_nn (861352641/5000000000) (877061907/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2292138341/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (726998093/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2282294607/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (587129601/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-65842627/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-403322697/2500000000) := imul_px (-65842627/400000000) (-403322697/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (142866973/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (754388289/10000000000) := imul_nn (142866973/2000000000) (754388289/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (323036333/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (80918849/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (93644671/312500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1845018147/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-825355163/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1620717483/10000000000) := imul_px (-825355163/5000000000) (-1620717483/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-73147921/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-13664069/250000000) := imul_px (-73147921/1250000000) (-13664069/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-50231883/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-326015899/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (301430763/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1571736767/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (708229/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-427191149/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-815438117/10000000000) := imul_px (-427191149/5000000000) (-815438117/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-736669469/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-719761003/5000000000) := imul_px (-736669469/5000000000) (-719761003/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-929509979/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-17835219/156250000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (469053583/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (212993941/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1376013/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (15298089/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (140125973/5000000000) := imul_nn (15298089/625000000) (140125973/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1621607449/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-199638693/1250000000) := imul_px (-1621607449/10000000000) (-199638693/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-807125267/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-86120207/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-683500283/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (834703/78125000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (669263/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (177002364006603250099/4096000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5781941/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5657/1024) (10827/1048576) (by norm_num) hx22
  have hc22r : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7327861891/10000000000) := cos_encl2 _ (5657/1024) (isub (1796347713/2500000000) (7327861891/10000000000) (imul_nn (145128659/200000000) (7256819793/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35521049/5000000000) (35521049/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6805006221/10000000000) := sin_encl2 _ (5657/1024) (iadd (-6955232591/10000000000) (-6805006221/10000000000) (imul_py (-860037849/1250000000) (-343996801/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-74929799/10000000000) (74929799/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7327861891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6805006221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1132772541/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (116926833/1000000000) := imul_nn (1132772541/10000000000) (116926833/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-221961967/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1072805133/10000000000) := imul_px (-221961967/2000000000) (-1072805133/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-481477993/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (15403313/500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-896655059/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-965963149/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (321947/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (325915/2097152) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (89773902643348430089/2048000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (402097/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (12587/2048) (687/65536) (by norm_num) hx23
  have hc23r : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920379287/10000000000) := cos_encl2 _ (12587/2048) (isub (1236395329/1250000000) (9920379287/10000000000) (imul_nn (4952749409/5000000000) (9906043101/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-7168093/5000000000) (7168093/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263674719/10000000000) := sin_encl2 _ (12587/2048) (iadd (-367858941/2500000000) (-1263674719/10000000000) (imul_py (-1367592813/10000000000) (-136751767/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-103842951/10000000000) (103842951/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9920379287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1263674719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (189806827/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (770855049/5000000000) := imul_nn (189806827/1250000000) (770855049/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-57168363/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-193994657/10000000000) := imul_px (-57168363/2500000000) (-193994657/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (1036976623/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (924888179/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-202198357/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-579978903/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2510889/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (635565/4194304) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (181984896487160318263/4096000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (469183/1048576) (491329/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (469/1024) (11073/1048576) (by norm_num) hx24
  have hc24r : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4508021973/5000000000) := cos_encl2 _ (469/1024) (isub (8922158881/10000000000) (4508021973/5000000000) (imul_nn (56055321/62500000) (8969351467/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-46692479/10000000000) (46692479/10000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2258168949/5000000000) := sin_encl2 _ (469/1024) (iadd (865331603/2000000000) (2258168949/5000000000) (imul_nn (4421374687/10000000000) (2210810613/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-369987/39062500) (369987/39062500) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4508021973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2258168949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (133529607/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (683102843/5000000000) := imul_nn (133529607/1000000000) (683102843/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (647530437/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (684362959/10000000000) := imul_nn (647530437/10000000000) (684362959/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2372272693/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (803995511/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1374453133/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-475594847/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-653246353/5000000000) (-954469091/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-19224223631/10000000000) (-207778837/312500000) hT hI24 (by norm_num)
  have e3 := icmul (400588821/125000000) (2049308529/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (11516389343/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (25185544589/10000000000) := iadd (11516389343/10000000000) (25185544589/10000000000) (iadd (-20530716337/10000000000) (-12165427/16000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16582452541/5000000000) (2811334401/625000000) hT hS24 (by norm_num)
  have f2 := imul_nx (95676307/5000000000) (279185793/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (1942591311/1250000000) (2053088877/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (202272781/125000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (14624633657/5000000000) := isub (202272781/125000000) (14624633657/5000000000) (isub (4075816687/1250000000) (22394998901/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (153/256) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (25/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-27751053/500000000) (-134312007/2500000000) hM hr24 (by norm_num)
  have u2 := imul_nn (181052419/200000000) (9572059063/10000000000) hT hi24 (by norm_num)
  have hY := iadd (849759989/1000000000) (1806962207/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9333869489/5000000000) (2388608513/1250000000) hT hr24 (by norm_num)
  have v2 := imul_py (-278022453/10000000000) (-8141557/312500000) hM hi24 (by norm_num)
  have hYI := isub (9464134401/5000000000) (19386890557/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-477783203/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979369155169/5000000000) (-19568557173/100000000) hm hsq (by norm_num)
  have hwi := imul_nn (13106460571/5000000000) (13659000397/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-267603941697/10000000000) (-130649087443/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (424341607/2500000000) (934771393/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-265906575269/10000000000) (-2594286321/100000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1750100529/5000000000) (1866100401/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-134048794597/10000000000) (-494970171/39062500) hw hi24 (by norm_num)
  have hZI := isub (65106282417/5000000000) (137780995399/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1215139421/2000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (20035950783/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3470252081/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (5065884787/2500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1215139421/2000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3470252081/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (19/32) (153/256) (28645/2048) (635565/4194304) (1215139421/2000000000) (3470252081/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (153/256) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-103/256) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5543417/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6376615643/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-635061759/1000000000) := imul_px (-6376615643/10000000000) (-635061759/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1766311599/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1729735429/10000000000) := imul_px (-1766311599/10000000000) (-1729735429/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3623384357/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (364938241/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1766311599/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1729735429/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8700927/16777216) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2443031497/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4851724461/10000000000) := imul_px (-2443031497/5000000000) (-4851724461/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1731218901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1775979139/10000000000) := imul_nn (1731218901/10000000000) (1775979139/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1262678637/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1202342051/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-17546349/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4624371/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1831619/4194304) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (148986429/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3765648679/10000000000) := imul_nn (148986429/400000000) (3765648679/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2199432291/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1123155629/5000000000) := imul_nn (2199432291/10000000000) (1123155629/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (307747761/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (640826657/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2164339593/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (286569371/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6411745/16777216) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-667399151/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1647724651/5000000000) := imul_px (-667399151/2000000000) (-1647724651/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-474872861/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-462790799/2500000000) := imul_px (-474872861/2500000000) (-462790799/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-875013667/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-366071337/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (264848149/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (110347943/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5749805/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (678274969/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1709203423/5000000000) := imul_nn (678274969/2000000000) (1709203423/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-142994999/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-243782191/10000000000) := imul_px (-142994999/5000000000) (-243782191/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1258180589/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (671566043/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-21141849/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (197609581/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2621875/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1536569487/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1489063663/10000000000) := imul_px (-1536569487/10000000000) (-1489063663/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1350568493/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1370940579/5000000000) := imul_nn (1350568493/5000000000) (1370940579/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (979791691/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1197200509/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2679995137/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2939490739/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4841531/16777216) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1008681571/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-986076647/5000000000) := imul_px (-1008681571/5000000000) (-986076647/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-418321703/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2046834007/10000000000) := imul_px (-418321703/2000000000) (-2046834007/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1037571451/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-154990557/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (294193311/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (223164183/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4512437/16777216) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1021289637/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2085392653/10000000000) := imul_nn (1021289637/5000000000) (2085392653/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-345823691/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-210517313/1250000000) := imul_px (-345823691/2000000000) (-210517313/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1005007823/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (327609967/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1140731833/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-197870443/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4237053/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (352355987/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1805125541/10000000000) := imul_nn (352355987/2000000000) (1805125541/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (70018713/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (896942531/5000000000) := imul_nn (70018713/400000000) (896942531/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1383393879/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3115565409/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (76216999/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (100240329/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4002445/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1252041711/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1207778489/10000000000) := imul_px (-1252041711/10000000000) (-1207778489/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1005887747/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2050669869/10000000000) := imul_nn (1005887747/5000000000) (2050669869/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1514746047/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (47694673/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1310755743/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3053073159/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3799625/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2227413907/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-274834671/1250000000) := imul_px (-2227413907/10000000000) (-274834671/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-223696573/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-81203837/2000000000) := imul_px (-223696573/5000000000) (-81203837/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-35633393/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-18180653/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (108705917/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1323526987/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1811069/8388608) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-287683341/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-534363859/10000000000) := imul_px (-287683341/5000000000) (-534363859/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-4082971/19531250) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2060140403/10000000000) := imul_px (-4082971/19531250) (-2060140403/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-644017271/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-825254307/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (20909297/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (586913571/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3465211/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1417376999/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (291610747/2000000000) := imul_nn (1417376999/10000000000) (291610747/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-744201467/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-723973121/5000000000) := imul_px (-744201467/5000000000) (-723973121/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (129342457/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (158199857/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-702382873/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-861032671/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (207827/1048576) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (482545823/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (78270311/400000000) := imul_nn (482545823/2500000000) (78270311/400000000) hp15 hc15 (by norm_num)
  have hi15 : (4881733/156250000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (350748213/10000000000) := imul_nn (4881733/156250000) (350748213/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2059525749/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2589557203/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-546167417/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-255142229/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1599707/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (888164903/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (464500831/5000000000) := imul_nn (888164903/10000000000) (464500831/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1647492981/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1682491377/10000000000) := imul_nn (1647492981/10000000000) (1682491377/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (736922663/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (703711773/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (555158147/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1172206919/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3085565/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-64401101/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-120822503/2000000000) := imul_px (-64401101/1000000000) (-120822503/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (851872503/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (69392687/400000000) := imul_nn (851872503/5000000000) (69392687/400000000) hp17 hs17 (by norm_num)
  have hS17 : (1151839821/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (58288927/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2258903153/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1453512047/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2981939/16777216) := rpow_mid 18 (by norm_num) rp101 rp102 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1627584949/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-797589233/5000000000) := imul_px (-1627584949/10000000000) (-797589233/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (706315069/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (745918613/10000000000) := imul_nn (706315069/10000000000) (745918613/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (676094693/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (329816971/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1482609111/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3652942707/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1443561/8388608) := rpow_mid 19 (by norm_num) rp103 rp104 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1631832847/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1602183559/10000000000) := imul_px (-1631832847/10000000000) (-1602183559/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-578491227/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-540312471/10000000000) := imul_px (-578491227/10000000000) (-540312471/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-477869077/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-11316627/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (477345399/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (778157559/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1399979/8388608) := rpow_mid 20 (by norm_num) rp105 rp106 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-422221229/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1611903/20000000) := imul_px (-422221229/5000000000) (-1611903/20000000) hp20 hc20 (by norm_num)
  have hi20 : (-364049547/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1422774943/10000000000) := imul_px (-364049547/2500000000) (-1422774943/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-450045153/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-43554687/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (930528807/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1689855293/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2719491/16777216) := rpow_mid 21 (by norm_num) rp107 rp108 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (241875739/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (270448/9765625) := imul_nn (241875739/10000000000) (270448/9765625) hp21 hc21 (by norm_num)
  have hi21 : (-801218241/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-197278547/1250000000) := imul_px (-801218241/5000000000) (-197278547/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1558304873/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-811928423/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-26876307/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (111626917/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1306587/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2644923/16777216) := rpow_mid 22 (by norm_num) rp109 rp110 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (177002364006603250099/4096000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5781941/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5657/1024) (10827/1048576) (by norm_num) hx22
  have hc22r : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7327861891/10000000000) := cos_encl2 _ (5657/1024) (isub (1796347713/2500000000) (7327861891/10000000000) (imul_nn (145128659/200000000) (7256819793/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35521049/5000000000) (35521049/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6805006221/10000000000) := sin_encl2 _ (5657/1024) (iadd (-6955232591/10000000000) (-6805006221/10000000000) (imul_py (-860037849/1250000000) (-343996801/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-74929799/10000000000) (74929799/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7327861891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6805006221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (69948571/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1155235199/10000000000) := imul_nn (69948571/625000000) (1155235199/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1096490303/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1059929449/10000000000) := imul_px (-1096490303/10000000000) (-1059929449/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-439127737/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (42913347/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-884198989/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-237075633/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1272111/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2575581/16777216) := rpow_mid 23 (by norm_num) rp111 rp112 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (89773902643348430089/2048000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (402097/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (12587/2048) (687/65536) (by norm_num) hx23
  have hc23r : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920379287/10000000000) := cos_encl2 _ (12587/2048) (isub (1236395329/1250000000) (9920379287/10000000000) (imul_nn (4952749409/5000000000) (9906043101/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-7168093/5000000000) (7168093/5000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263674719/10000000000) := sin_encl2 _ (12587/2048) (iadd (-367858941/2500000000) (-1263674719/10000000000) (imul_py (-1367592813/10000000000) (-136751767/1000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-103842951/10000000000) (103842951/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9920379287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1263674719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (187496197/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (761471403/5000000000) := imul_nn (187496197/1250000000) (761471403/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-112944901/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-95816523/5000000000) := imul_px (-112944901/5000000000) (-95816523/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (1060841839/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (933124791/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-99714389/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-569967789/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-2933101/39062500) (-42267917/1000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-27893737041/10000000000) (-796827771/500000000) hT hI23 (by norm_num)
  have e3 := icmul (4312412531/1250000000) (17513842269/5000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (5854689351/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (4667112487/2500000000) := iadd (5854689351/10000000000) (4667112487/2500000000) (iadd (-28644610897/10000000000) (-1635923459/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (926925449/625000000) (815715321/312500000) hT hS23 (by norm_num)
  have f2 := imul_nx (454193081/10000000000) (100298653/1250000000) hM hI23 (by norm_num)
  have f3 := icmul (-2597732723/5000000000) (-2203780029/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (9217989009/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (30844162637/10000000000) := isub (9217989009/5000000000) (30844162637/10000000000) (isub (350710449/250000000) (25648697191/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (153/256) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (25/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15318663/250000000) (-597644127/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3159479189/10000000000) (-107162921/400000000) hT hi23 (by norm_num)
  have hY := iadd (-3772225709/10000000000) (-102397411/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (20969911579/10000000000) (852044857/400000000) hT hr23 (by norm_num)
  have v2 := imul_nx (76353791/10000000000) (90885351/10000000000) hM hi23 (by norm_num)
  have hYI := isub (5219756557/2500000000) (10612383817/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1210174561/5000000000) (-2381286621/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122420667559/625000000) (-978424043953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2730512619/1000000000) (14205360413/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-37287934993/1250000000) (-293521259671/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-641769211/10000000000) (-10465129/200000000) hwi hi23 (by norm_num)
  have hZ := iadd (-59789049831/2000000000) (-294044516121/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (819137171/2000000000) (432679029/1000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (9374918991/2500000000) (44245728569/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-20075021357/5000000000) (-16586442837/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3204956483/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (9744592061/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7678123031/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (20284457909/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3204956483/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7678123031/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (153/256) (77/128) (28645/2048) (2575581/16777216) (3204956483/5000000000) (7678123031/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (155/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-101/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp114 rp115 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt113.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt113.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt113.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt113.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6367542771/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6342150187/10000000000) := imul_px (-6367542771/10000000000) (-6342150187/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1729759313/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1694815103/10000000000) := imul_px (-1729759313/10000000000) (-1694815103/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3632457229/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3657849813/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1729759313/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1694815103/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp117 rp118 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt116.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4853204817/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2409392523/5000000000) := imul_px (-4853204817/10000000000) (-2409392523/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (175684309/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (360307121/2000000000) := imul_nn (175684309/1000000000) (360307121/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-305186897/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1160935233/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27083777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (53360251/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp120 rp121 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt119.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt119.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt119.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt119.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (372469587/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (753171917/2000000000) := imul_nn (372469587/1000000000) (753171917/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2152380299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (88002073/400000000) := imul_nn (2152380299/10000000000) (88002073/400000000) hp4 hs4 (by norm_num)
  have hS4 : (1251974141/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (40701943/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (544866019/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2306772327/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp123 rp124 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt122.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-83388339/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-82375013/250000000) := imul_px (-83388339/250000000) (-82375013/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-462909293/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-902248801/5000000000) := imul_px (-462909293/2500000000) (-902248801/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-415792639/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-86259521/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40978363/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (20090989/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp126 rp127 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3364155557/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (847875693/2500000000) := imul_nn (3364155557/10000000000) (847875693/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-518451/16000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-17578419/625000000) := imul_px (-518451/16000000) (-17578419/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2532570279/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (675356651/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3795029/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (221020021/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-744561597/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1442126279/10000000000) := imul_px (-744561597/5000000000) (-1442126279/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (540087491/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (685119141/2500000000) := imul_nn (540087491/2000000000) (685119141/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (208689417/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (50372013/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (676058121/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (592299317/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt131.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt131.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt131.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt131.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2028911727/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-198407793/1000000000) := imul_px (-2028911727/10000000000) (-198407793/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-511900533/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1001439623/5000000000) := imul_px (-511900533/2500000000) (-1001439623/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-492732321/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-144955521/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (41039397/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (958617339/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1000018667/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2042650889/10000000000) := imul_nn (1000018667/5000000000) (2042650889/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1744044667/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-849812489/5000000000) := imul_px (-1744044667/10000000000) (-849812489/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (253643173/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (329468321/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-217482863/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-741007639/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt137.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (886271603/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (907591119/5000000000) := imul_nn (886271603/5000000000) (907591119/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1707833981/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1750877503/10000000000) := imul_nn (1707833981/10000000000) (1750877503/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1393557949/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1566527761/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (310209833/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (126233733/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt140.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt140.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt140.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt140.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1207840509/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-581943493/5000000000) := imul_px (-1207840509/10000000000) (-581943493/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2012530437/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2050777141/10000000000) := imul_nn (2012530437/10000000000) (2050777141/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1579275389/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (246146067/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2632950103/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (612129401/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt143.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2212254877/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-87380203/400000000) := imul_px (-2212254877/10000000000) (-87380203/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-406056341/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-366226337/10000000000) := imul_px (-406056341/10000000000) (-366226337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-19780609/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-215336539/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1113446881/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (673605167/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp147 rp148 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-37801329/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-281953727/5000000000) := imul_px (-37801329/625000000) (-281953727/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-206022533/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-507412011/2500000000) := imul_px (-206022533/1000000000) (-507412011/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-77362547/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-779243993/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (10416777/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (41548289/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp150 rp151 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt149.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (275502269/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1418353889/10000000000) := imul_nn (275502269/2000000000) (1418353889/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-748671857/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-728548127/5000000000) := imul_px (-748671857/5000000000) (-728548127/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (139710593/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (79888737/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-665337641/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-79232363/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp153 rp154 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt152.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (59865559/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (970779827/5000000000) := imul_nn (59865559/312500000) (970779827/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (137035307/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (312547653/10000000000) := imul_nn (137035307/5000000000) (312547653/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2055408481/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (51613391/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-264151167/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-479775977/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp156 rp157 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (908350359/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (474226863/5000000000) := imul_nn (908350359/10000000000) (474226863/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (2520541/15625000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (411990521/2500000000) := imul_nn (2520541/15625000) (411990521/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (74093971/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (882280819/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (139135393/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1168186107/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp159 rp160 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-30249637/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-28304319/500000000) := imul_px (-30249637/500000000) (-28304319/500000000) hp17 hc17 (by norm_num)
  have hi17 : (848231019/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1726566013/10000000000) := imul_nn (848231019/5000000000) (1726566013/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (23587661/100000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (92594903/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (225300361/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (72368803/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2948461/16777216) := rpow_mid 18 (by norm_num) rp162 rp163 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt161.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt161.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt161.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt161.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1595562301/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-97694107/625000000) := imul_px (-1595562301/10000000000) (-97694107/625000000) hp18 hc18 (by norm_num)
  have hi18 : (728573979/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (15355409/200000000) := imul_nn (728573979/10000000000) (15355409/200000000) hp18 hs18 (by norm_num)
  have hS18 : (763203799/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (87495699/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2981577589/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (366252257/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1427053/8388608) := rpow_mid 19 (by norm_num) rp165 rp166 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1623379991/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-797318681/5000000000) := imul_px (-1623379991/10000000000) (-797318681/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-540360327/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-50300151/1000000000) := imul_px (-540360327/10000000000) (-50300151/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-13440253/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-97353089/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1220608631/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (157976053/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (345923/2097152) := rpow_mid 20 (by norm_num) rp168 rp169 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-13484019/156250000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-4124237/50000000) := imul_px (-13484019/156250000) (-4124237/50000000) hp20 hc20 (by norm_num)
  have hi20 : (-1422860103/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-694701289/5000000000) := imul_px (-1422860103/10000000000) (-694701289/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1682767/9765625) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-509776789/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1018357159/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (885059241/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2687341/16777216) := rpow_mid 21 (by norm_num) rp171 rp172 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt170.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt170.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt170.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt170.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (2075967/100000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (242064893/10000000000) := imul_nn (2075967/100000000) (242064893/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1588024367/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-782331789/5000000000) := imul_px (-1588024367/10000000000) (-782331789/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-378889177/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-155497737/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-71208401/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (25681863/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (153371791/5000000000) (301927313/5000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-7964075521/10000000000) (1436152853/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (43595307/100000000) (5083362753/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-3297801239/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (1711904617/2000000000) := iadd (-3297801239/10000000000) (1711904617/2000000000) (iadd (-7657331939/10000000000) (869040083/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21187823187/10000000000) (-54321707/50000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-81860939/10000000000) (226976779/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-33348511707/10000000000) (-16428967569/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (2860783793/2500000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (11283015623/5000000000) := isub (2860783793/2500000000) (11283015623/5000000000) (isub (-10707399983/5000000000) (-10782480461/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (155/256) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (27/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-96447731/10000000000) (-16380677/2000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-2775117167/1250000000) (-10932017157/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-22297385067/10000000000) (-21945937699/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1450440029/5000000000) (135364863/400000000) hT hr21 (by norm_num)
  have v2 := imul_nx (617308677/10000000000) (632728459/10000000000) hM hi21 (by norm_num)
  have hYI := isub (2268151599/10000000000) (1383406449/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2412414551/10000000000) (-47467041/200000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956879215837/10000000000) (-390999498367/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (567678833/200000000) (14744768143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-236845879/50000000) (-40585102781/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-234150511/500000000) (-4441131969/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-2602609301/500000000) (-180104939/40000000) g1 g2 (by norm_num)
  have g3 := imul_nn (589241261/10000000000) (142767629/2000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (61178267411/2000000000) (310757187803/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-155083973271/5000000000) (-30517749891/1000000000) g3 g4 (by norm_num)
  have hPR2 : (1867152829/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (3905908017/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4414451769/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (10110466813/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1867152829/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4414451769/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (77/128) (155/256) (57263/4096) (2687341/16777216) (1867152829/2500000000) (4414451769/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (155/256) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-101/256) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5513479/8388608) := rpow_mid 2 (by norm_num) rp173 rp174 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt113.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt113.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt113.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt113.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1270064957/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6325001519/10000000000) := imul_px (-1270064957/2000000000) (-6325001519/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1725082003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-845116229/5000000000) := imul_px (-1725082003/10000000000) (-845116229/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (729935043/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3674998481/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1725082003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-845116229/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8626567/16777216) := rpow_mid 3 (by norm_num) rp175 rp176 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt116.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt116.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt116.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt116.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2416211087/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4798149857/10000000000) := imul_px (-2416211087/5000000000) (-4798149857/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (437329967/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (112113811/625000000) := imul_nn (437329967/2500000000) (112113811/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1182746959/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-70196961/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4847573/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51794259/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7247555/16777216) := rpow_mid 4 (by norm_num) rp177 rp178 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt119.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt119.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt119.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt119.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3704580339/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3745521519/10000000000) := imul_nn (3704580339/10000000000) (3745521519/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2140756189/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2188170129/10000000000) := imul_nn (2140756189/10000000000) (2188170129/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (126091669/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2622370143/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1082497027/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2291758647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6331631/16777216) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt122.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3314629551/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3274349867/10000000000) := imul_px (-3314629551/10000000000) (-3274349867/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-46000821/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1793188331/10000000000) := imul_px (-46000821/250000000) (-1793188331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-792796171/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-162994931/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (162480607/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (124642579/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5669879/16777216) := rpow_mid 6 (by norm_num) rp181 rp182 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3340691979/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (336784833/1000000000) := imul_nn (3340691979/10000000000) (336784833/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-80442969/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-27929307/1000000000) := imul_px (-80442969/2500000000) (-27929307/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (4976359/19531250) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1357934303/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1594669/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (109638623/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5164635/16777216) := rpow_mid 7 (by norm_num) rp183 rp184 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt128.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt128.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt128.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt128.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-738923491/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-715603051/5000000000) := imul_px (-738923491/5000000000) (-715603051/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2679988999/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (21757797/80000000) := imul_nn (2679988999/10000000000) (21757797/80000000) hp7 hs7 (by norm_num)
  have hS7 : (535024413/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (160582813/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2683178337/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2939001871/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4763513/16777216) := rpow_mid 8 (by norm_num) rp185 rp186 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt131.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt131.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt131.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt131.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-503124471/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-393605413/2000000000) := imul_px (-503124471/2500000000) (-393605413/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-507759271/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1986676281/10000000000) := imul_px (-507759271/2500000000) (-1986676281/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-471224529/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-683364561/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (652141253/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (95232559/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2217819/8388608) := rpow_mid 9 (by norm_num) rp187 rp188 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (991472489/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2025193809/10000000000) := imul_nn (991472489/5000000000) (2025193809/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-864569781/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-105318747/625000000) := imul_px (-864569781/5000000000) (-105318747/625000000) hp9 hs9 (by norm_num)
  have hS9 : (13006199/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (10483041/78125000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1076998309/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-366387181/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2080757/8388608) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt137.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1756671919/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1798928607/10000000000) := imul_nn (1756671919/10000000000) (1798928607/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (846271049/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (867599837/5000000000) := imul_nn (846271049/5000000000) (867599837/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2797167839/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (628151571/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (615543789/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (31325791/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1964081/8388608) := rpow_mid 11 (by norm_num) rp191 rp192 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt140.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt140.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt140.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt140.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1196579479/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1153036129/10000000000) := imul_px (-1196579479/10000000000) (-1153036129/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (996883861/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (101582859/500000000) := imul_nn (996883861/5000000000) (101582859/500000000) hp11 hs11 (by norm_num)
  have hS11 : (40014709/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (993860863/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2609311511/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (758520623/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3726573/16777216) := rpow_mid 12 (by norm_num) rp193 rp194 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt143.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2190884981/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1081701861/5000000000) := imul_px (-2190884981/10000000000) (-1081701861/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-201066963/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-362688753/10000000000) := imul_px (-201066963/5000000000) (-362688753/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-590296621/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-43920499/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (441435517/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2671393739/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1775139/8388608) := rpow_mid 13 (by norm_num) rp195 rp196 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-598791651/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-558285649/10000000000) := imul_px (-598791651/10000000000) (-558285649/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1019843217/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2009413723/10000000000) := imul_px (-1019843217/5000000000) (-2009413723/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-74318017/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-146793529/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (167491151/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (41373751/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1697249/8388608) := rpow_mid 14 (by norm_num) rp197 rp198 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt149.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt149.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt149.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt149.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (340845889/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (350951887/2500000000) := imul_nn (340845889/2500000000) (350951887/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1481987269/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1442152241/10000000000) := imul_px (-1481987269/10000000000) (-1442152241/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (43573821/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (669839903/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-657248059/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-31206889/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (813905/4194304) := rpow_mid 15 (by norm_num) rp199 rp200 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt152.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1895540079/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1921129339/10000000000) := imul_nn (1895540079/10000000000) (1921129339/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (67796681/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (30925883/1000000000) := imul_nn (67796681/2500000000) (30925883/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (2069835363/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1295484621/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-521654697/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-94182679/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3130857/16777216) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt155.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt155.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt155.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt155.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (35942619/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (187647387/2000000000) := imul_nn (35942619/400000000) (187647387/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (159576919/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (815105077/5000000000) := imul_nn (159576919/1000000000) (815105077/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1484200419/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3529206177/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (138114949/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1159296759/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1509009/8388608) := rpow_mid 17 (by norm_num) rp203 rp204 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt158.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt158.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt158.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt158.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-18697937/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-559855893/10000000000) := imul_px (-18697937/312500000) (-559855893/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (419447589/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (853781421/5000000000) := imul_nn (419447589/2500000000) (853781421/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1185033427/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (742337571/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (278781269/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2866859601/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2915359/16777216) := rpow_mid 18 (by norm_num) rp205 rp206 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt161.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt161.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt161.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt161.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-394412281/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-193194569/1250000000) := imul_px (-394412281/2500000000) (-193194569/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (720394199/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (189787697/2500000000) := imul_nn (720394199/10000000000) (189787697/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (79241773/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (355948433/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2950644351/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3626010389/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2821467/16777216) := rpow_mid 19 (by norm_num) rp207 rp208 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-802407667/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-197050153/1250000000) := imul_px (-802407667/5000000000) (-197050153/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-534180871/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-497249227/10000000000) := imul_px (-534180871/10000000000) (-497249227/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-203099401/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-38151873/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (60411587/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1564380581/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2735189/16777216) := rpow_mid 20 (by norm_num) rp209 rp210 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-213234393/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-163050233/2000000000) := imul_px (-213234393/2500000000) (-163050233/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-351576733/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-274647667/2000000000) := imul_px (-351576733/2500000000) (-274647667/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-208166897/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-967858657/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (252539137/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1755522827/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (378069787/10000000000) (657026769/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (3528889171/2500000000) (24542603429/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-213234393/125000000) (-163050233/100000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-2565124969/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (4447303449/5000000000) := iadd (-2565124969/10000000000) (4447303449/5000000000) (iadd (14493626471/10000000000) (12599815099/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23281759811/10000000000) (-13524501487/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-86576077/1250000000) (-394592401/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-351576733/125000000) (-274647667/100000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (457759929/1000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (15294245769/10000000000) := isub (457759929/1000000000) (15294245769/10000000000) (isub (-2288716741/1000000000) (-12831892871/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (155/256) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (27/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (159228743/5000000000) (336510527/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-983024339/500000000) (-19189128257/10000000000) hT hi20 (by norm_num)
  have hY := iadd (-9671014647/5000000000) (-1885261773/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2384851767/2000000000) (-11392020429/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (67052653/1250000000) (17338501/312500000) hM hi20 (by norm_num)
  have hYI := isub (-12479090867/10000000000) (-11928441653/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-480834961/2000000000) (-147819519/625000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956870976091/10000000000) (-1954989252089/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (29475631713/10000000000) (15290870667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (39845181633/2500000000) (166908877907/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-1075182871/2500000000) (-4047706741/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (19384999381/1250000000) (81430585583/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2608431621/10000000000) (-2403004309/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (67116654637/2500000000) (275196121871/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-69451138373/2500000000) (-270869622857/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3753675271/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (19244209759/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9384301143/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (816206711/400000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3753675271/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9384301143/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (155/256) (39/64) (57263/4096) (2735189/16777216) (3753675271/5000000000) (9384301143/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (155/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-101/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp114 rp115 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3179686867/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3166722681/5000000000) := imul_px (-3179686867/5000000000) (-3166722681/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-88076781/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1725058181/10000000000) := imul_px (-88076781/500000000) (-1725058181/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1820313133/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1833277319/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-88076781/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1725058181/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp117 rp118 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-973027879/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-966189629/2000000000) := imul_px (-973027879/2000000000) (-966189629/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (861902691/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1768373859/10000000000) := imul_nn (861902691/5000000000) (1768373859/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1224513129/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1164393507/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-18865119/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21657839/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp120 rp121 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (740909029/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (749062421/2000000000) := imul_nn (740909029/2000000000) (749062421/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (2187553933/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1117089971/5000000000) := imul_nn (2187553933/10000000000) (1117089971/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (155002001/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1290459299/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (429964739/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (113874781/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp123 rp124 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3316082493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3274796487/10000000000) := imul_px (-3316082493/10000000000) (-3274796487/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-377517431/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-73582473/400000000) := imul_px (-377517431/2000000000) (-73582473/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-836050477/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-693877889/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (13111827/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (87586759/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp126 rp127 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1683860637/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3394564581/10000000000) := imul_nn (1683860637/5000000000) (3394564581/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-17749707/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-242081901/10000000000) := imul_px (-17749707/625000000) (-242081901/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2531670797/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (675171673/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-5439693/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97925947/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp129 rp130 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1524933901/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1477787891/10000000000) := imul_px (-1524933901/10000000000) (-1477787891/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1340341461/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1360559209/5000000000) := imul_nn (1340341461/5000000000) (1360559209/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1966283/19531250) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1222898801/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (53178483/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (364621289/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp132 rp133 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-500260771/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-122262413/625000000) := imul_px (-500260771/2500000000) (-122262413/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-518671957/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-507568789/2500000000) := imul_px (-518671957/2500000000) (-507568789/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-248576547/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-733299807/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (292118161/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (221673789/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2025122787/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1033785279/5000000000) := imul_nn (2025122787/10000000000) (1033785279/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-342868227/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-834872679/5000000000) := imul_px (-342868227/2000000000) (-834872679/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1030816599/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1334270751/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1130104813/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-391525101/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp138 rp139 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (109125279/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (357792453/2000000000) := imul_nn (109125279/625000000) (357792453/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (346958729/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (355564487/2000000000) := imul_nn (346958729/2000000000) (355564487/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2776821063/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (390404127/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (9448263/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (994772233/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp141 rp142 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-620184431/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1196518023/10000000000) := imul_px (-620184431/5000000000) (-1196518023/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1993019133/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2031551369/10000000000) := imul_nn (1993019133/10000000000) (2031551369/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1536452201/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1926714993/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (519541593/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1513161801/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2205897897/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2177438599/10000000000) := imul_px (-2205897897/10000000000) (-2177438599/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-44307149/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-100524281/2500000000) := imul_px (-44307149/1000000000) (-100524281/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-10460089/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-125361803/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (86185459/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1312113239/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp147 rp148 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-142407677/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-264518323/5000000000) := imul_px (-142407677/2500000000) (-264518323/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1034820311/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-81584093/400000000) := imul_px (-1034820311/5000000000) (-81584093/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-309769101/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-194940063/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (84995853/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (584624153/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp150 rp151 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (280568131/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (721550011/5000000000) := imul_nn (280568131/2000000000) (721550011/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1473137961/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-716548193/5000000000) := imul_px (-1473137961/10000000000) (-716548193/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (163764251/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (66333977/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-347035527/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-848472233/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp153 rp154 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (119367041/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (968083823/5000000000) := imul_nn (119367041/625000000) (968083823/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (19321457/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (347057439/10000000000) := imul_nn (19321457/625000000) (347057439/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2073636907/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (324938427/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-269749699/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-250707397/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp156 rp157 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (878597531/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (918994481/10000000000) := imul_nn (878597531/10000000000) (918994481/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (407436519/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (832183813/5000000000) := imul_nn (407436519/2500000000) (832183813/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1476117219/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3518501897/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6884341/125000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9085569/78125000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp159 rp160 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-79615371/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-597463437/10000000000) := imul_px (-79615371/1250000000) (-597463437/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1684992979/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (13725789/80000000) := imul_nn (1684992979/10000000000) (13725789/80000000) hp17 hs17 (by norm_num)
  have hS17 : (231531147/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (146051923/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2235740259/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2878676457/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2948461/16777216) := rpow_mid 18 (by norm_num) rp162 rp163 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1609312177/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-24644837/156250000) := imul_px (-1609312177/10000000000) (-24644837/156250000) hp18 hc18 (by norm_num)
  have hi18 : (139677069/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (368772121/5000000000) := imul_nn (139677069/2000000000) (368772121/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (705999293/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (335942223/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (733531401/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3616220699/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1427053/8388608) := rpow_mid 19 (by norm_num) rp165 rp166 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-403292961/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-395965317/2500000000) := imul_px (-403292961/2500000000) (-395965317/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-571875827/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-33383347/625000000) := imul_px (-571875827/10000000000) (-33383347/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-907172551/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-30011547/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2362249777/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3082087147/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (345923/2097152) := rpow_mid 20 (by norm_num) rp168 rp169 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-834618429/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-39828763/500000000) := imul_px (-834618429/10000000000) (-39828763/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-359814287/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-351555683/2500000000) := imul_px (-359814287/2500000000) (-351555683/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-87089549/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-259166909/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (922992629/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (335172883/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2687341/16777216) := rpow_mid 21 (by norm_num) rp171 rp172 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (3734629/156250000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (68416191/2500000000) := imul_nn (3734629/156250000) (68416191/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-791746187/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-194946297/1250000000) := imul_px (-791746187/5000000000) (-194946297/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-375693681/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-95375359/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-132099949/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (116294039/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (75257119/2500000000) (119752361/2000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-923828867/1000000000) (1626583373/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (78427209/156250000) (1436740011/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-1958959409/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3986152611/5000000000) := iadd (-1958959409/5000000000) (3986152611/5000000000) (iadd (-4468630097/5000000000) (1112672589/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4203806833/2000000000) (-1333368941/1250000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-46335907/10000000000) (65791967/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-16626669927/5000000000) (-4093872237/1250000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (11468775863/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (22632724233/10000000000) := isub (11468775863/10000000000) (22632724233/10000000000) (isub (-21282202033/10000000000) (-10620615621/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (155/256) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (27/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-21807661/2000000000) (-47149691/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-5537004279/2500000000) (-436062883/200000000) hT hi21 (by norm_num)
  have hY := iadd (-22257055421/10000000000) (-5474360883/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (208843809/625000000) (3827698811/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (615299249/10000000000) (630922743/10000000000) hM hi21 (by norm_num)
  have hYI := isub (2710578201/10000000000) (1606199781/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2412414551/10000000000) (-47467041/200000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958722746373/10000000000) (-391368030667/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28397331237/10000000000) (29503440857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-53603339813/10000000000) (-1461614397/312500000) hw hr21 (by norm_num)
  have g2 := imul_px (-4671847361/10000000000) (-885752731/2000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-29137593587/5000000000) (-51200424359/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (678742379/10000000000) (403702609/5000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (30518299337/1000000000) (310162253167/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-77370877697/2500000000) (-38046948519/1250000000) g3 g4 (by norm_num)
  have hPR2 : (1359910441/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (9448828323/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (269827091/312500000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (10034797749/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1359910441/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (269827091/312500000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (77/128) (155/256) (28645/2048) (2687341/16777216) (1359910441/2000000000) (269827091/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (155/256) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-101/256) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5513479/8388608) := rpow_mid 2 (by norm_num) rp173 rp174 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6342177837/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6316320231/10000000000) := imul_px (-6342177837/10000000000) (-6316320231/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-878386193/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-860196881/5000000000) := imul_px (-878386193/5000000000) (-860196881/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3657822163/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3683679769/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-878386193/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-860196881/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8626567/16777216) := rpow_mid 3 (by norm_num) rp175 rp176 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt3.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-968861129/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4810260871/10000000000) := imul_px (-968861129/2000000000) (-4810260871/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (429105909/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (880400619/5000000000) := imul_nn (429105909/2500000000) (880400619/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-593241741/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-563290551/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-32279/8000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10101869/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7247555/16777216) := rpow_mid 4 (by norm_num) rp177 rp178 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3684538439/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (232817813/625000000) := imul_nn (3684538439/10000000000) (232817813/625000000) hp4 hc4 (by norm_num)
  have hi4 : (435147973/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (555528483/2500000000) := imul_nn (435147973/2000000000) (555528483/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2498054957/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1299251953/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (427078223/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (35351897/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6331631/16777216) := rpow_mid 5 (by norm_num) rp179 rp180 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-659060077/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1627136229/5000000000) := imul_px (-659060077/2000000000) (-1627136229/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1875757521/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1828032797/10000000000) := imul_px (-1875757521/10000000000) (-1828032797/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-199311357/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-81971069/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (129816797/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (434488611/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5669879/16777216) := rpow_mid 6 (by norm_num) rp181 rp182 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3344232827/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (210680549/625000000) := imul_nn (3344232827/10000000000) (210680549/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-35251819/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-240393481/10000000000) := imul_px (-35251819/1250000000) (-240393481/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2546987399/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (339390029/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-11190479/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (19409513/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5164635/16777216) := rpow_mid 7 (by norm_num) rp183 rp184 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-756693259/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-58663907/400000000) := imul_px (-756693259/5000000000) (-58663907/400000000) hp7 hc7 (by norm_num)
  have hi7 : (2660384053/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2700513067/10000000000) := imul_nn (2660384053/10000000000) (2700513067/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1033600881/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1248522557/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (527600619/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2894608197/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4763513/16777216) := rpow_mid 8 (by norm_num) rp185 rp186 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-992427349/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-970186641/5000000000) := imul_px (-992427349/5000000000) (-970186641/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1028951829/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1006925281/5000000000) := imul_px (-1028951829/5000000000) (-1006925281/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-951253817/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-27674029/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (580099437/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (176151527/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2217819/8388608) := rpow_mid 9 (by norm_num) rp187 rp188 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2007816051/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (512475127/2500000000) := imul_nn (2007816051/10000000000) (512475127/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-339937977/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1655475683/10000000000) := imul_px (-339937977/2000000000) (-1655475683/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (528281117/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1358049783/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69974403/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-24209939/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2080757/8388608) := rpow_mid 10 (by norm_num) rp189 rp190 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt24.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1730370803/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (886471707/5000000000) := imul_nn (1730370803/10000000000) (886471707/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (859630183/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1761903333/10000000000) := imul_nn (859630183/5000000000) (1761903333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2786933037/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3130993197/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (299834959/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (197437057/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1964081/8388608) := rpow_mid 11 (by norm_num) rp191 rp192 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1228804561/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1185362949/10000000000) := imul_px (-1228804561/10000000000) (-1185362949/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1974438321/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (62894083/312500000) := imul_nn (1974438321/10000000000) (62894083/312500000) hp11 hs11 (by norm_num)
  have hS11 : (389532119/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (243203781/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2574108239/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2999795941/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3726573/16777216) := rpow_mid 12 (by norm_num) rp193 rp194 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2184589407/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-431281101/2000000000) := imul_px (-2184589407/10000000000) (-431281101/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-438791517/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-398213043/10000000000) := imul_px (-438791517/10000000000) (-398213043/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-626460931/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-210775257/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1067658361/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1300791449/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1775139/8388608) := rpow_mid 13 (by norm_num) rp195 rp196 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-281975959/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-523762481/10000000000) := imul_px (-281975959/5000000000) (-523762481/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2049007863/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1009634383/5000000000) := imul_px (-2049007863/10000000000) (-1009634383/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1190412849/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-367268869/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (86308859/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (145578533/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1697249/8388608) := rpow_mid 14 (by norm_num) rp197 rp198 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1388453089/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1428299889/10000000000) := imul_nn (1388453089/10000000000) (1428299889/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-729014883/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-354599629/2500000000) := imul_px (-729014883/5000000000) (-354599629/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (2475503/125000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (693762151/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1371720907/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-26127637/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (813905/4194304) := rpow_mid 15 (by norm_num) rp199 rp200 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1889776143/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (191579407/1000000000) := imul_nn (1889776143/10000000000) (191579407/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (305890371/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (171702741/5000000000) := imul_nn (305890371/10000000000) (171702741/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2087816383/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2609556221/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-133228817/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-246339451/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3130857/16777216) := rpow_mid 16 (by norm_num) rp201 rp202 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (869133149/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (909095027/10000000000) := imul_nn (869133149/10000000000) (909095027/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1612190211/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (65857559/400000000) := imul_nn (1612190211/10000000000) (65857559/400000000) hp16 hs16 (by norm_num)
  have hS16 : (739237383/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (219915703/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (21854387/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1153760073/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1509009/8388608) := rpow_mid 17 (by norm_num) rp203 rp204 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-314956389/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-295443803/5000000000) := imul_px (-314956389/5000000000) (-295443803/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1666447529/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1696839789/10000000000) := imul_nn (1666447529/10000000000) (1696839789/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1163518377/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1463881821/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (553201801/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1425299931/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2915359/16777216) := rpow_mid 18 (by norm_num) rp205 rp206 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1591244633/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1559561389/10000000000) := imul_px (-1591244633/10000000000) (-1559561389/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (43159031/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (364631963/5000000000) := imul_nn (43159031/625000000) (364631963/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (735792121/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1368202253/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (29033517/100000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (894965947/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2821467/16777216) := rpow_mid 19 (by norm_num) rp207 rp208 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-63788957/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-313149673/2000000000) := imul_px (-63788957/400000000) (-313149673/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-565335967/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-264012623/5000000000) := imul_px (-565335967/10000000000) (-264012623/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-214732951/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1543329/78125000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2338015733/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1525919271/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2735189/16777216) := rpow_mid 20 (by norm_num) rp209 rp210 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-824908703/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-393653971/5000000000) := imul_px (-824908703/10000000000) (-393653971/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-711256609/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-347465701/2500000000) := imul_px (-711256609/5000000000) (-347465701/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1683840507/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-492427027/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (183100503/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (830987869/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2624171/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2655571/16777216) := rpow_mid 21 (by norm_num) rp211 rp212 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (9447621/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (270429473/10000000000) := imul_nn (9447621/400000000) (270429473/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1564772177/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1541132607/10000000000) := imul_px (-1564772177/10000000000) (-1541132607/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-723824991/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-714424581/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-324634831/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (120843131/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (279072101/10000000000) (571143157/10000000000) hM hS21 (by norm_num)
  have e2 := imul_px (-9081215561/10000000000) (13204771/78125000) hT hI21 (by norm_num)
  have e3 := icmul (198400041/400000000) (5679018933/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-768428487/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3970186389/5000000000) := iadd (-768428487/2000000000) (3970186389/5000000000) (iadd (-440107173/500000000) (452270769/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20248014519/10000000000) (-2496954027/2500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-5959549/1250000000) (64039293/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-32860215717/10000000000) (-32363784747/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (92653227/78125000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (22920076001/10000000000) := isub (92653227/78125000) (22920076001/10000000000) (isub (-20504171691/10000000000) (-2485034929/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (155/256) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (27/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-106692879/10000000000) (-92261923/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-10943090579/5000000000) (-10772689999/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-21992874037/10000000000) (-21637641921/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (330199659/1000000000) (378244739/1000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (150501231/2500000000) (617351523/10000000000) hM hi21 (by norm_num)
  have hYI := isub (2684645067/10000000000) (1590221233/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-480834961/2000000000) (-147819519/625000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958714506627/10000000000) (-1956831913589/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5897907257/2000000000) (30596160889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-52969413179/10000000000) (-462185157/100000000) hw hr21 (by norm_num)
  have g2 := imul_px (-4787602129/10000000000) (-4544728593/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-14439253827/2500000000) (-50763244293/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (139302981/2000000000) (827410367/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (60314749369/2000000000) (153247098133/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-305797681361/10000000000) (-150373168239/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6747484019/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (585480261/312500000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (56599431/62500000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (6522981/3200000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6747484019/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (56599431/62500000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (155/256) (39/64) (28645/2048) (2655571/16777216) (6747484019/10000000000) (56599431/62500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (153/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-103/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt213.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt213.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt213.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt213.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3192944271/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-397520329/625000000) := imul_px (-3192944271/5000000000) (-397520329/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1798029159/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-352708397/2000000000) := imul_px (-1798029159/10000000000) (-352708397/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1807055729/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (227479671/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1798029159/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-352708397/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt214.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt214.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt214.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt214.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-983918427/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4885609839/10000000000) := imul_px (-983918427/2000000000) (-4885609839/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (212904191/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1747324919/10000000000) := imul_nn (212904191/1250000000) (1747324919/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1305480677/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1245935103/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-94795631/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-8108533/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt215.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt215.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt215.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt215.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1861956517/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (235329849/625000000) := imul_nn (1861956517/5000000000) (235329849/625000000) hp4 hc4 (by norm_num)
  have hi4 : (56156513/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2293295887/10000000000) := imul_nn (56156513/250000000) (2293295887/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2418432357/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2519342481/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2151464889/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2277078821/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt216.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt216.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt216.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt216.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1669284677/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3296655309/10000000000) := imul_px (-1669284677/5000000000) (-3296655309/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1945462277/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1897082509/10000000000) := imul_px (-1945462277/10000000000) (-1897082509/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-920136997/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-194328207/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (51500653/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (47499539/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt217.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt217.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt217.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt217.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1709148377/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3445091137/10000000000) := imul_nn (1709148377/5000000000) (3445091137/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-49576621/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-51303559/2500000000) := imul_px (-49576621/2000000000) (-51303559/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2498159757/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2667778309/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-41880493/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (43695519/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt218.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt218.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt218.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt218.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1582623741/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-76773643/500000000) := imul_px (-1582623741/10000000000) (-76773643/500000000) hp7 hc7 (by norm_num)
  have hi7 : (540445983/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (685794651/2500000000) := imul_nn (540445983/2000000000) (685794651/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (57221001/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1132305449/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1330174711/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (72949017/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt219.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt219.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt219.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt219.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-250638669/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-489883023/2500000000) := imul_px (-250638669/1250000000) (-489883023/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-266975579/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2090984447/10000000000) := imul_px (-266975579/1250000000) (-2090984447/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-136196667/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-827226643/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (52454479/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (826976233/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt220.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt220.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt220.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt220.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2084219341/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (265957597/1250000000) := imul_nn (2084219341/10000000000) (265957597/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-342945367/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-83432789/500000000) := imul_px (-342945367/2000000000) (-83432789/500000000) hp9 hs9 (by norm_num)
  have hS9 : (198929201/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1300434133/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-238036409/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-841679547/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt221.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt221.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt221.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt221.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (437566481/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (17943257/100000000) := imul_nn (437566481/2500000000) (17943257/100000000) hp10 hc10 (by norm_num)
  have hi10 : (358665633/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1837111683/10000000000) := imul_nn (358665633/2000000000) (1837111683/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2744911929/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3094759833/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15078653/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (124429017/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt222.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt222.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt222.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt222.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-647746019/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-312810129/2500000000) := imul_px (-647746019/5000000000) (-312810129/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2011028071/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2050357933/10000000000) := imul_nn (2011028071/10000000000) (2050357933/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1449419891/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1843519317/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2614174191/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3045790069/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt223.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt223.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt223.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt223.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-140131449/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2212703279/10000000000) := imul_px (-140131449/625000000) (-2212703279/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-243732063/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-446167943/10000000000) := imul_px (-243732063/5000000000) (-446167943/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-792683293/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-184591981/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (425342013/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1299811063/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt224.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt224.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt224.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt224.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-54651777/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-126159917/2500000000) := imul_px (-54651777/1000000000) (-126159917/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-26504677/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-261258143/1250000000) := imul_px (-26504677/125000000) (-261258143/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1339201063/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-87382363/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1267181/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (254778491/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt225.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt225.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt225.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt225.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1457978777/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1498941527/10000000000) := imul_nn (1457978777/10000000000) (1498941527/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-295637033/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1437071201/10000000000) := imul_px (-295637033/2000000000) (-1437071201/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (59388857/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (625117897/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-73592463/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-927514219/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt226.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt226.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt226.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt226.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1943987553/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1971544301/10000000000) := imul_nn (1943987553/10000000000) (1971544301/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (70141561/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (24398899/625000000) := imul_nn (70141561/2000000000) (24398899/625000000) hp15 hs15 (by norm_num)
  have hS15 : (2062765267/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1298331099/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-224228291/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-107426367/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt227.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt227.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt227.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt227.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (108313833/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (453837187/5000000000) := imul_nn (108313833/1250000000) (453837187/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1682405039/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1717336879/10000000000) := imul_nn (1682405039/10000000000) (1717336879/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2929275931/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (876084143/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (17539487/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (295051261/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt228.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt228.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt228.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt228.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-8550353/125000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-321978819/5000000000) := imul_px (-8550353/125000000) (-321978819/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (342041817/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1741966661/10000000000) := imul_nn (342041817/2000000000) (1741966661/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2245247691/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1430189467/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2271472669/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (584434341/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt229.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt229.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt229.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt229.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-82976567/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-203399303/1250000000) := imul_px (-82976567/500000000) (-203399303/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (683199037/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (361598467/5000000000) := imul_nn (683199037/10000000000) (361598467/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (585716351/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (123318451/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1477335853/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3645368639/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt230.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt230.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt230.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt230.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1639670449/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-100564781/625000000) := imul_px (-1639670449/10000000000) (-100564781/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-77161447/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-28906439/500000000) := imul_px (-77161447/1250000000) (-28906439/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-526977049/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-187925993/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (233738013/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3067239859/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (708229/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt231.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt231.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt231.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt231.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-825734923/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-78688239/1000000000) := imul_px (-825734923/10000000000) (-78688239/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-372287717/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1455759591/10000000000) := imul_px (-372287717/2500000000) (-1455759591/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1879689021/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-145341797/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (424114631/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (402870067/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1376013/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt232.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt232.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt232.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt232.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (2767189/100000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (62525939/2000000000) := imul_nn (2767189/100000000) (62525939/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-80816909/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-318246189/2000000000) := imul_px (-80816909/500000000) (-318246189/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1602970121/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-850104681/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-384054459/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (20249323/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (669263/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (17708582215284389917/409600000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2912481/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2839/512) (5345/524288) (by norm_num) hx22
  have hc22r : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (233281101/312500000) := cos_encl2 _ (2839/512) (isub (1831847057/2500000000) (233281101/312500000) (imul_nn (3697999773/5000000000) (3698191957/5000000000) pt233.1 hd22.1 (by norm_num)) (imul_nx (-34305659/5000000000) (34305659/5000000000) pt233.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654290713/10000000000) := sin_encl2 _ (2839/512) (iadd (-1361089889/2000000000) (-6654290713/10000000000) (imul_py (-6730044949/10000000000) (-6729695209/10000000000) pt233.2 hd22.1 (by norm_num)) (imul_px (-4712781/625000000) (4712781/625000000) pt233.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (233281101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6654290713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1155158341/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (47645999/400000000) := imul_nn (1155158341/10000000000) (47645999/400000000) hp22 hc22 (by norm_num)
  have hi22 : (-33934679/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-262261231/2500000000) := imul_px (-33934679/312500000) (-262261231/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-22390589/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (170522647/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-927009323/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1028795601/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (321947/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (325915/2097152) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (8981623181526346087/204800000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3227761/524288) (3238799/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6315/1024) (5519/524288) (by norm_num) hx23
  have hc23r : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310774233/312500000) := cos_encl2 _ (6315/1024) (isub (4959908821/5000000000) (310774233/312500000) (imul_nn (993202139/1000000000) (2483142927/2500000000) pt234.1 hd23.1 (by norm_num)) (imul_nx (-3050937/2500000000) (3050937/2500000000) pt234.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1054697443/10000000000) := sin_encl2 _ (6315/1024) (iadd (-1263875231/10000000000) (-1054697443/10000000000) (imul_py (-579659227/5000000000) (-57962711/500000000) pt234.2 hd23.1 (by norm_num)) (imul_px (-104556777/10000000000) (104556777/10000000000) pt234.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (310774233/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1054697443/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1522853627/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (386375367/2500000000) := imul_nn (1522853627/10000000000) (386375367/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-98208403/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-161913241/10000000000) := imul_px (-98208403/5000000000) (-161913241/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (1075041847/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (943273381/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-512608863/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-595354421/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2510889/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (635565/4194304) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (18207070394057968729/409600000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (30703/65536) (32081/65536) hx24r (by norm_num)
  have hd24 := dtrig _ (981/2048) (689/65536) (by norm_num) hx24
  have hc24r : (4412799393/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (356919997/400000000) := cos_encl2 _ (981/2048) (isub (4412799393/5000000000) (356919997/400000000) (imul_nn (887405413/1000000000) (8874544581/10000000000) pt235.1 hd24.1 (by norm_num)) (imul_px (-3028459/625000000) (3028459/625000000) pt235.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4515398651/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (940450993/2000000000) := sin_encl2 _ (981/2048) (iadd (4515398651/10000000000) (940450993/2000000000) (imul_nn (4608699451/10000000000) (921790833/2000000000) pt235.2 hd24.1 (by norm_num)) (imul_px (-58313/6250000) (58313/6250000) pt235.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4412799393/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (356919997/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4515398651/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (940450993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1320844823/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (676053339/5000000000) := imul_nn (1320844823/10000000000) (676053339/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (675777483/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (356267533/5000000000) := imul_nn (675777483/10000000000) (356267533/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (239588667/1000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1265099/3906250) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1374657969/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-29885861/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2450371/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2481381/16777216) := rpow_mid 25 (by norm_num) rp237 rp238 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (2305117450083063703/51200000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1112605/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2151/2048) (11293/1048576) (by norm_num) hx25
  have hc25r : (4879444743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266651203/2500000000) := cos_encl2 _ (2151/2048) (isub (4879444743/10000000000) (1266651203/2500000000) (imul_nn (621610071/1250000000) (4973168987/10000000000) pt236.1 hd25.1 (by norm_num)) (imul_px (-3737433/400000000) (3737433/400000000) pt236.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8621626211/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8729249867/10000000000) := sin_encl2 _ (2151/2048) (iadd (8621626211/10000000000) (8729249867/10000000000) (imul_nn (4337593233/5000000000) (2168922403/2500000000) pt236.2 hd25.1 (by norm_num)) (imul_px (-10712051/2000000000) (10712051/2000000000) pt236.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4879444743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1266651203/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8621626211/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8729249867/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (178164987/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (37468007/500000000) := imul_nn (178164987/2500000000) (37468007/500000000) hp25 hc25 (by norm_num)
  have hi25 : (1259218623/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1291072057/10000000000) := imul_nn (1259218623/10000000000) (1291072057/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1554273309/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (199400679/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-57719673/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (812898281/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2393601/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (303033/2097152) := rpow_mid 26 (by norm_num) rp240 rp241 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (18665635066319656473/409600000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664801/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1637/1024) (11487/1048576) (by norm_num) hx26
  have hc26r : (-387835039/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168806079/10000000000) := cos_encl2 _ (1637/1024) (isub (-387835039/10000000000) (-168806079/10000000000) (imul_py (-27832891/1000000000) (-17394513/625000000) pt239.1 hd26.1 (by norm_num)) (imul_px (-109506129/10000000000) (109506129/10000000000) pt239.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4996238517/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999834991/2000000000) := sin_encl2 _ (1637/1024) (iadd (4996238517/5000000000) (1999834991/2000000000) (imul_nn (1249440761/1250000000) (9996125901/10000000000) pt239.2 hd26.1 (by norm_num)) (imul_nx (-1524527/5000000000) (1524527/5000000000) pt239.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387835039/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168806079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4996238517/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1999834991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-56041153/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-12041759/5000000000) := imul_px (-56041153/10000000000) (-12041759/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1425624073/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1444854729/10000000000) := imul_nn (1425624073/10000000000) (1444854729/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (610501093/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1981965031/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1310184727/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (225775301/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-402586647/2500000000) (-245631299/2000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (9162656617/5000000000) (31593659491/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (-728534989/5000000000) (-156542867/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (3814474167/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (3717416441/1250000000) := iadd (3814474167/2500000000) (3717416441/1250000000) (iadd (8357483323/5000000000) (7591375749/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21347416759/5000000000) (55468891447/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-917212161/10000000000) (-131786159/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (18533112949/5000000000) (18783111477/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (3534847/6250000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (1931987771/1000000000) := isub (3534847/6250000) (1931987771/1000000000) (isub (21610989077/5000000000) (7048262951/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (153/256) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (25/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (2422463/2500000000) (22766719/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (19939942173/10000000000) (10109221009/5000000000) hT hi26 (by norm_num)
  have hY := iadd (797985281/400000000) (20241208737/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-784206731/10000000000) (-10526617/312500000) hT hr26 (by norm_num)
  have v2 := imul_py (-293486117/5000000000) (-114718187/2000000000) hM hi26 (by norm_num)
  have hYI := isub (-52653949/2500000000) (25012049/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-477783203/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1960582709909/10000000000) (-489674811959/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (26225280761/10000000000) (27330875397/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4717236859/10000000000) (5493665781/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (3738739157/10000000000) (3948914457/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (528498501/625000000) (14936246019/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-153165377/10000000000) (-31579851/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-283275720001/10000000000) (-69809219987/2500000000) hw hi26 (by norm_num)
  have hZI := isub (279083714571/10000000000) (283212560299/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2582197393/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (198123881/100000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (160629851/250000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (10166459087/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2582197393/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (160629851/250000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (19/32) (153/256) (57317/4096) (303033/2097152) (2582197393/5000000000) (160629851/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (153/256) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-103/256) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5543417/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt213.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt213.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt213.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt213.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6368621719/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1268625479/2000000000) := imul_px (-6368621719/10000000000) (-1268625479/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1793167463/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1758773493/10000000000) := imul_px (-1793167463/10000000000) (-1758773493/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3631378281/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (731374521/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1793167463/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1758773493/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8700927/16777216) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt214.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt214.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt214.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt214.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1224631273/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4864688169/10000000000) := imul_px (-1224631273/2500000000) (-4864688169/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1695939763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (869921197/5000000000) := imul_nn (1695939763/10000000000) (869921197/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1267146811/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-301953891/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-972277/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-18931099/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1831619/4194304) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt215.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt215.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt215.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt215.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3703801841/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1872471467/5000000000) := imul_nn (3703801841/10000000000) (1872471467/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (223412947/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (114045539/500000000) := imul_nn (223412947/1000000000) (114045539/500000000) hp4 hs4 (by norm_num)
  have hS4 : (243665503/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (253712737/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (213690177/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2261979681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6411745/16777216) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt216.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt216.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt216.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt216.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3317645931/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3275994849/10000000000) := imul_px (-3317645931/10000000000) (-3275994849/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1933269711/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-471298327/2500000000) := imul_px (-1933269711/10000000000) (-471298327/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-880990901/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-738867479/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (203632059/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (376786373/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5749805/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt217.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt217.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt217.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt217.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3394455237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (855265641/2500000000) := imul_nn (3394455237/10000000000) (855265641/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-246154187/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-203782933/10000000000) := imul_px (-246154187/10000000000) (-203782933/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (157091521/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (536439017/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2657633/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2162543/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2621875/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt218.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt218.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt218.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt218.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1570639407/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23810087/156250000) := imul_px (-1570639407/10000000000) (-23810087/156250000) hp7 hc7 (by norm_num)
  have hi7 : (2681767413/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (272240603/1000000000) := imul_nn (2681767413/10000000000) (272240603/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (942824929/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1158349517/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (527849057/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (289540947/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4841531/16777216) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt219.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt219.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt219.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt219.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-497222049/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-97183993/500000000) := imul_px (-497222049/2500000000) (-97183993/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-529631541/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-259258599/1250000000) := imul_px (-529631541/2500000000) (-259258599/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1046063267/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-785330343/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (520719121/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (410670339/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4512437/16777216) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt220.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt220.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt220.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt220.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2066407253/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2109477643/10000000000) := imul_nn (2066407253/10000000000) (2109477643/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-212509083/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-51699849/312500000) := imul_px (-212509083/1250000000) (-51699849/312500000) hp9 hs9 (by norm_num)
  have hS9 : (510171993/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (13241473/100000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1179353543/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-83305449/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4237053/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt221.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt221.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt221.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt221.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (216824231/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (355651807/2000000000) := imul_nn (216824231/1250000000) (355651807/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (355454101/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (910330953/5000000000) := imul_nn (355454101/2000000000) (910330953/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1377468917/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (620481267/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (298958481/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (123450927/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4002445/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt222.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt222.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt222.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt222.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1283414151/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-619787561/5000000000) := imul_px (-1283414151/10000000000) (-619787561/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (199227913/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2031242423/10000000000) := imul_nn (199227913/1000000000) (2031242423/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1471523683/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1862831213/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (647549023/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3018849839/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3799625/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt223.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt223.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt223.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt223.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2220444699/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2191329339/10000000000) := imul_px (-2220444699/10000000000) (-2191329339/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-482755273/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-110464529/2500000000) := imul_px (-482755273/10000000000) (-110464529/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-93615127/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-164249063/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2107440819/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2576991723/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1811069/8388608) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt224.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt224.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt224.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt224.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-541069341/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-249804391/5000000000) := imul_px (-541069341/10000000000) (-249804391/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1049617699/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-517307183/2500000000) := imul_px (-1049617699/5000000000) (-517307183/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1289990357/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-207026727/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (8205421/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (507762991/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3465211/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt225.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt225.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt225.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt225.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1443025811/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (741784503/5000000000) := imul_nn (1443025811/10000000000) (741784503/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1463025513/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-711166331/5000000000) := imul_px (-1463025513/10000000000) (-711166331/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (76517727/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (327731049/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-363705023/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-914569671/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (207827/1048576) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt226.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt226.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt226.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt226.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1923531769/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1950798639/10000000000) := imul_nn (1923531769/10000000000) (1950798639/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (347017451/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (48284321/1250000000) := imul_nn (347017451/10000000000) (48284321/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (2076567223/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2606260737/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1107802641/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-528295103/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1599707/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt227.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt227.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt227.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt227.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (42858831/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (89789701/1000000000) := imul_nn (42858831/500000000) (89789701/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (166428219/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (424709481/2500000000) := imul_nn (166428219/1000000000) (424709481/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2933743843/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3504157747/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (556479549/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1170542821/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3085565/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt228.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt228.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt228.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt228.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-169124883/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-159217543/2500000000) := imul_px (-169124883/2500000000) (-159217543/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1691386343/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (172279383/1000000000) := imul_nn (1691386343/10000000000) (172279383/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2257244311/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (114691503/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (561966473/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2893336651/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2981939/16777216) := rpow_mid 18 (by norm_num) rp101 rp102 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt229.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt229.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt229.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt229.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1640899431/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1608926007/10000000000) := imul_px (-1640899431/10000000000) (-1608926007/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (675528801/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (14301549/200000000) := imul_nn (675528801/10000000000) (14301549/200000000) hp18 hs18 (by norm_num)
  have hS18 : (7704311/125000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (39323799/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2923394693/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3608414101/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1443561/8388608) := rpow_mid 19 (by norm_num) rp103 rp104 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt230.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt230.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt230.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt230.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1620919221/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1590636151/10000000000) := imul_px (-1620919221/10000000000) (-1590636151/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-305116123/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-285758757/5000000000) := imul_px (-305116123/5000000000) (-285758757/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1004574341/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-332274583/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2313162447/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3036896587/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1399979/8388608) := rpow_mid 20 (by norm_num) rp105 rp106 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt231.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt231.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt231.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt231.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-163225673/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-48607999/625000000) := imul_px (-163225673/2000000000) (-48607999/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1471826163/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1438823623/10000000000) := imul_px (-1471826163/10000000000) (-1438823623/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-910351353/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1110002567/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (210334071/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (399518241/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2719491/16777216) := rpow_mid 21 (by norm_num) rp107 rp108 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt232.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt232.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt232.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt232.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (54689501/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (77233431/2500000000) := imul_nn (54689501/2000000000) (77233431/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-399307377/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-62896771/400000000) := imul_px (-399307377/2500000000) (-62896771/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-1547255201/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-801068843/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-94486653/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (25653689/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1306587/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2644923/16777216) := rpow_mid 22 (by norm_num) rp109 rp110 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (17708582215284389917/409600000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2912481/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2839/512) (5345/524288) (by norm_num) hx22
  have hc22r : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (233281101/312500000) := cos_encl2 _ (2839/512) (isub (1831847057/2500000000) (233281101/312500000) (imul_nn (3697999773/5000000000) (3698191957/5000000000) pt233.1 hd22.1 (by norm_num)) (imul_nx (-34305659/5000000000) (34305659/5000000000) pt233.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654290713/10000000000) := sin_encl2 _ (2839/512) (iadd (-1361089889/2000000000) (-6654290713/10000000000) (imul_py (-6730044949/10000000000) (-6729695209/10000000000) pt233.2 hd22.1 (by norm_num)) (imul_px (-4712781/625000000) (4712781/625000000) pt233.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (233281101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6654290713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (228258853/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1176854229/10000000000) := imul_nn (228258853/2000000000) (1176854229/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-268219259/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-129556801/1250000000) := imul_px (-268219259/2500000000) (-129556801/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-50745117/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (187892693/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-91438513/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1010800719/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1272111/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2575581/16777216) := rpow_mid 23 (by norm_num) rp111 rp112 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (8981623181526346087/204800000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3227761/524288) (3238799/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6315/1024) (5519/524288) (by norm_num) hx23
  have hc23r : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310774233/312500000) := cos_encl2 _ (6315/1024) (isub (4959908821/5000000000) (310774233/312500000) (imul_nn (993202139/1000000000) (2483142927/2500000000) pt234.1 hd23.1 (by norm_num)) (imul_nx (-3050937/2500000000) (3050937/2500000000) pt234.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1054697443/10000000000) := sin_encl2 _ (6315/1024) (iadd (-1263875231/10000000000) (-1054697443/10000000000) (imul_py (-579659227/5000000000) (-57962711/500000000) pt234.2 hd23.1 (by norm_num)) (imul_px (-104556777/10000000000) (104556777/10000000000) pt234.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (310774233/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1054697443/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (300863007/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1526688023/10000000000) := imul_nn (300863007/2000000000) (1526688023/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-194025817/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-4998193/312500000) := imul_px (-194025817/10000000000) (-4998193/312500000) hp23 hs23 (by norm_num)
  have hS23 : (1098354099/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1902473409/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2022796077/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-234148579/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2479911/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1255447/8388608) := rpow_mid 24 (by norm_num) rp242 rp243 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (18207070394057968729/409600000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (30703/65536) (32081/65536) hx24r (by norm_num)
  have hd24 := dtrig _ (981/2048) (689/65536) (by norm_num) hx24
  have hc24r : (4412799393/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (356919997/400000000) := cos_encl2 _ (981/2048) (isub (4412799393/5000000000) (356919997/400000000) (imul_nn (887405413/1000000000) (8874544581/10000000000) pt235.1 hd24.1 (by norm_num)) (imul_px (-3028459/625000000) (3028459/625000000) pt235.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4515398651/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (940450993/2000000000) := sin_encl2 _ (981/2048) (iadd (4515398651/10000000000) (940450993/2000000000) (imul_nn (4608699451/10000000000) (921790833/2000000000) pt235.2 hd24.1 (by norm_num)) (imul_px (-58313/6250000) (58313/6250000) pt235.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4412799393/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (356919997/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4515398651/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (940450993/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1304548949/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1335424601/10000000000) := imul_nn (1304548949/10000000000) (1335424601/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (667440103/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (351871961/5000000000) := imul_nn (667440103/10000000000) (351871961/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (300362881/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (323789801/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-677677987/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-466998973/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-325687007/2500000000) (-957406683/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-3793209881/2000000000) (-6531828897/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (3913646847/1250000000) (4006273803/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (11040377343/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (6140238711/2500000000) := iadd (11040377343/10000000000) (6140238711/2500000000) (iadd (-20268797433/10000000000) (-374461779/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16804481887/5000000000) (1812369143/400000000) hT hS24 (by norm_num)
  have f2 := imul_nx (186069903/10000000000) (272659503/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (2002320309/1250000000) (1055615883/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (202172383/125000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (145522981/50000000) := isub (202172383/125000000) (145522981/50000000) (isub (1033238899/312500000) (2820197417/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (153/256) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (25/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-268649871/5000000000) (-519781221/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (4667681091/5000000000) (2461943993/2500000000) hT hi24 (by norm_num)
  have hY := iadd (219951561/250000000) (9327994751/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9123243321/5000000000) (18687141567/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-283146969/10000000000) (-132966583/5000000000) hM hi24 (by norm_num)
  have hYI := isub (578513119/312500000) (2371286067/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1210174561/5000000000) (-2381286621/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392115016103/2000000000) (-979345809221/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (27318000793/10000000000) (28424110413/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-261820019463/10000000000) (-10220836369/400000000) hw hr24 (by norm_num)
  have g2 := imul_nn (911656463/5000000000) (400065899/2000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-259996706537/10000000000) (-25352057973/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1781883461/5000000000) (3795825631/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-68987139827/5000000000) (-26146186711/2000000000) hw hi24 (by norm_num)
  have hZI := isub (134294700477/10000000000) (28354021057/2000000000) g3 g4 (by norm_num)
  have hPR2 : (684201703/1250000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (9640821917/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1430989483/2000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (20340643607/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (684201703/1250000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1430989483/2000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (153/256) (77/128) (57317/4096) (1255447/8388608) (684201703/1250000000) (1430989483/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (153/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-103/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11086829/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt244.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt244.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1594556301/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3176106771/5000000000) := imul_px (-1594556301/2500000000) (-3176106771/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-456658481/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-447729349/2500000000) := imul_px (-456658481/2500000000) (-447729349/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (905443699/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1823893229/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-456658481/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-447729349/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4350461/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt245.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt245.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-493184821/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4898362939/10000000000) := imul_px (-493184821/1000000000) (-4898362939/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (833859007/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1710932253/10000000000) := imul_nn (833859007/5000000000) (1710932253/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-655036707/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1250576481/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-15891591/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-79985143/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7326471/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt246.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (370227011/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (936121211/2500000000) := imul_nn (370227011/1000000000) (936121211/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (71262111/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1164226271/5000000000) := imul_nn (71262111/312500000) (1164226271/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (299024587/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2493908363/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1060735821/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2248467399/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1602935/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt247.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1658803691/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3275961083/10000000000) := imul_px (-1658803691/5000000000) (-3275961083/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1980544987/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-966525387/5000000000) := imul_px (-1980544987/10000000000) (-966525387/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-462705343/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-9775659/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (28185331/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2523333/80000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (718725/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt248.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt248.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3420927663/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (689458687/2000000000) := imul_nn (3420927663/10000000000) (689458687/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-25980279/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-20599729/1250000000) := imul_px (-25980279/1250000000) (-20599729/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2495516977/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (533048143/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-66915577/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (150618793/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5243745/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1617102261/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-62794823/400000000) := imul_px (-1617102261/10000000000) (-62794823/400000000) hp7 hc7 (by norm_num)
  have hi7 : (268205041/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1361669237/5000000000) := imul_nn (268205041/1000000000) (1361669237/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (219603679/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (54768507/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2615134833/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2873957267/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2420763/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt250.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-988012729/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1930462053/10000000000) := imul_px (-988012729/5000000000) (-1930462053/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1081272323/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-529512123/2500000000) := imul_px (-1081272323/5000000000) (-529512123/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-548805371/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-835091913/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (452590187/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (30236351/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (282027/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt251.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt251.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (527293231/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (134488193/625000000) := imul_nn (527293231/2500000000) (134488193/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-841698171/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1637930209/10000000000) := imul_px (-841698171/5000000000) (-1637930209/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (505781091/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (52668767/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-246161231/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-441010717/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (529631/2097152) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1722432731/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (883402921/5000000000) := imul_nn (1722432731/10000000000) (883402921/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1819966071/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (931852779/5000000000) := imul_nn (1819966071/10000000000) (931852779/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2733994913/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3083525017/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (147289979/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (245421031/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (500305/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1327417689/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1282459123/10000000000) := imul_px (-1327417689/10000000000) (-1282459123/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (99524623/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (253826341/1250000000) := imul_nn (99524623/500000000) (253826341/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (175822153/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (900532947/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (322456547/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (753073713/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (949905/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-558593217/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1102162527/5000000000) := imul_px (-558593217/2500000000) (-1102162527/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-524744423/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-482713087/10000000000) := imul_px (-524744423/10000000000) (-482713087/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-206948911/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-10081479/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2054907953/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (505916353/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3622133/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt255.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-50997073/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-58634927/1250000000) := imul_px (-50997073/1000000000) (-58634927/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2128685443/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2099098409/10000000000) := imul_px (-2128685443/10000000000) (-2099098409/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-668883187/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-54521161/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7377749/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (107620839/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1732603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt256.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (92663309/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (304737999/2000000000) := imul_nn (92663309/625000000) (304737999/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-18161951/125000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1411348561/10000000000) := imul_px (-18161951/125000000) (-1411348561/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (14484657/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (651351419/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-152673357/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-196173041/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3325227/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt257.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt257.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (193694757/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (491240321/2500000000) := imul_nn (193694757/1000000000) (491240321/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (48146461/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (424624907/10000000000) := imul_nn (48146461/1250000000) (424624907/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (104089707/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2616312703/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-570780941/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-278120149/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3199409/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt258.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt258.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1305863/15625000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (35069127/400000000) := imul_nn (1305863/15625000) (35069127/400000000) hp16 hc16 (by norm_num)
  have hi16 : (106149191/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1732845557/10000000000) := imul_nn (106149191/625000000) (1732845557/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (145877323/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1746520439/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (278412587/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1176605259/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (385695/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt259.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-143157403/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-169004137/2500000000) := imul_px (-143157403/2000000000) (-169004137/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (848724753/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (86475039/500000000) := imul_nn (848724753/5000000000) (86475039/500000000) hp17 hs17 (by norm_num)
  have hS17 : (440351889/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (281702433/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (56356867/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2906106039/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1490967/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1672394619/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1640508591/10000000000) := imul_px (-1672394619/10000000000) (-1640508591/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (40738451/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (172935897/2500000000) := imul_nn (40738451/625000000) (172935897/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (264682413/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1176515739/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (363261237/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3597849627/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2887117/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1628191391/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-49911601/312500000) := imul_px (-1628191391/10000000000) (-49911601/312500000) hp19 hc19 (by norm_num)
  have hi19 : (-648058649/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-152250691/2500000000) := imul_px (-648058649/10000000000) (-152250691/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-219765313/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-420655493/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2258031247/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2988846863/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2799953/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (708229/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt262.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-796206007/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-757140937/10000000000) := imul_px (-796206007/10000000000) (-757140937/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-376213687/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1471739931/10000000000) := imul_px (-376213687/2500000000) (-1471739931/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-473758143/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-117779643/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (753176499/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (379276733/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1359743/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1376013/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt263.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (19284781/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (172441553/5000000000) := imul_nn (19284781/625000000) (172441553/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-402606147/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-396177801/2500000000) := imul_px (-402606147/2500000000) (-396177801/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-396619019/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-208228331/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-857248089/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-4225267/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1322459/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (669263/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt264.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1176776023/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (121281323/1000000000) := imul_nn (1176776023/10000000000) (121281323/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1061863557/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-512266887/5000000000) := imul_px (-1061863557/10000000000) (-512266887/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-409700053/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (189949953/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-959555823/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-546069023/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (321947/2097152) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (325915/2097152) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (89858560987178491651/2048000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238597/524288) (3249467/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (99/16) (5435/524288) (by norm_num) hx23
  have hc23r : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982080279/5000000000) := cos_encl2 _ (99/16) (isub (9943817637/10000000000) (4982080279/5000000000) (imul_nn (2488430417/2500000000) (9954256527/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-9904031/10000000000) (9904031/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26629753/312500000) := sin_encl2 _ (99/16) (iadd (-264645959/2500000000) (-26629753/312500000) (imul_py (-477696817/5000000000) (-477671149/5000000000) pt265.2 hd23.1 (by norm_num)) (imul_px (-51595101/5000000000) (51595101/5000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4982080279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-26629753/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1526538017/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (61940563/400000000) := imul_nn (1526538017/10000000000) (61940563/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-82256401/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-13081923/1000000000) := imul_px (-82256401/5000000000) (-13081923/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (279209491/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1928413981/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-4069579/19531250) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-305739319/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2510889/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (635565/4194304) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (182156511393999056317/4096000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2091/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (1/2) (43/4096) (by norm_num) hx24
  have hc24r : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8826155937/10000000000) := cos_encl2 _ (1/2) (isub (34082077/39062500) (8826155937/10000000000) (imul_nn (877534203/1000000000) (8775825619/10000000000) pt266.1 hd24.1 (by norm_num)) (imul_px (-25165159/5000000000) (25165159/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (152699513/312500000) := sin_encl2 _ (1/2) (iadd (4701862171/10000000000) (152699513/312500000) (imul_nn (5992489/12500000) (4794255387/10000000000) pt266.2 hd24.1 (by norm_num)) (imul_px (-92129029/10000000000) (92129029/10000000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8826155937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (152699513/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1305790897/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (66871593/500000000) := imul_nn (1305790897/10000000000) (66871593/500000000) hp24 hc24 (by norm_num)
  have hi24 : (351841867/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (148087259/2000000000) := imul_nn (351841867/5000000000) (148087259/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2422628861/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3265845841/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-689970357/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-482520981/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2450371/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2481381/16777216) := rpow_mid 25 (by norm_num) rp237 rp238 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (23062038206739564019/512000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (278031/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1097/1024) (2801/262144) (by norm_num) hx25
  have hc25r : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (30523283/62500000) := cos_encl2 _ (1097/1024) (isub (4695862573/10000000000) (30523283/62500000) (imul_nn (4789657211/10000000000) (2394965321/5000000000) pt42.1 hd25.1 (by norm_num)) (imul_px (-46897319/5000000000) (46897319/5000000000) pt42.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829367107/10000000000) := sin_encl2 _ (1097/1024) (iadd (1745301101/2000000000) (8829367107/10000000000) (imul_nn (8777685757/10000000000) (1755637371/2000000000) pt42.2 hd25.1 (by norm_num)) (imul_px (-12795063/2500000000) (12795063/2500000000) pt42.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (30523283/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8829367107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (685847131/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (361155961/5000000000) := imul_nn (685847131/10000000000) (361155961/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (127453661/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (65293979/500000000) := imul_nn (127453661/1000000000) (65293979/500000000) hp25 hs25 (by norm_num)
  have hS25 : (388559499/1250000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3988157763/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-13175513/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (823358599/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2393601/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (303033/2097152) := rpow_mid 26 (by norm_num) rp240 rp241 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (186744319269723119229/4096000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687337/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1659/1024) (11479/1048576) (by norm_num) hx26
  have hc26r : (-602347827/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47954997/1250000000) := cos_encl2 _ (1659/1024) (isub (-602347827/10000000000) (-47954997/1250000000) (imul_py (-493008673/10000000000) (-49297913/1000000000) pt267.1 hd26.1 (by norm_num)) (imul_px (-54669577/5000000000) (54669577/5000000000) pt267.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1247730521/1250000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249154601/1250000000) := sin_encl2 _ (1659/1024) (iadd (1247730521/1250000000) (1249154601/1250000000) (imul_nn (9987241247/10000000000) (9987839729/10000000000) pt267.2 hd26.1 (by norm_num)) (imul_nx (-5397079/10000000000) (5397079/10000000000) pt267.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602347827/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47954997/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1247730521/1250000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1249154601/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-21759423/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-27366907/5000000000) := imul_px (-21759423/2500000000) (-27366907/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (284821417/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (721998341/5000000000) := imul_nn (284821417/2000000000) (721998341/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (30214383/100000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3933423949/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1318702981/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2267355281/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (292527/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2370545/16777216) := rpow_mid 27 (by norm_num) rp269 rp270 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (23613435206089495091/512000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241275/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (275/128) (11525/1048576) (by norm_num) hx27
  have hc27r : (-2776285839/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1073617073/2000000000) := cos_encl2 _ (275/128) (isub (-2776285839/5000000000) (-1073617073/2000000000) (imul_py (-1092098687/2000000000) (-682520451/1250000000) pt268.1 hd27.1 (by norm_num)) (imul_px (-92078243/10000000000) (92078243/10000000000) pt268.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8317007319/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8437546963/10000000000) := sin_encl2 _ (275/128) (iadd (8317007319/10000000000) (8437546963/10000000000) (imul_nn (837702413/1000000000) (1047191269/1250000000) pt268.2 hd27.1 (by norm_num)) (imul_nx (-60016811/10000000000) (60016811/10000000000) pt268.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2776285839/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1073617073/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8317007319/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8437546963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-784553351/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-748782113/10000000000) := imul_px (-784553351/10000000000) (-748782113/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (580060291/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (238437471/2000000000) := imul_nn (580060291/5000000000) (238437471/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (2236884949/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (796160459/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2478823563/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (864885659/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2289899/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2319905/16777216) := rpow_mid 28 (by norm_num) rp272 rp273 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (95495982954828972893/2048000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (693789/262144) (699619/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5443/2048) (2915/262144) (by norm_num) hx28
  have hc28r : (-1112963359/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8799697177/10000000000) := cos_encl2 _ (5443/2048) (isub (-1112963359/1250000000) (-8799697177/10000000000) (imul_py (-553248479/625000000) (-1770285677/2000000000) pt271.1 hd28.1 (by norm_num)) (imul_px (-6466401/1250000000) (6466401/1250000000) pt271.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (4553432727/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2375292751/5000000000) := sin_encl2 _ (5443/2048) (iadd (4553432727/10000000000) (2375292751/5000000000) (imul_nn (4651865303/10000000000) (2326076463/5000000000) pt271.2 hd28.1 (by norm_num)) (imul_nx (-1538009/156250000) (1538009/156250000) pt271.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1112963359/1250000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8799697177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (4553432727/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (2375292751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-615589443/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1201058493/10000000000) := imul_px (-615589443/5000000000) (-1201058493/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (621491733/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (656897251/10000000000) := imul_nn (621491733/10000000000) (656897251/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (1005706063/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1983583343/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (96884853/312500000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4116439887/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1121187/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2272069/16777216) := rpow_mid 29 (by norm_num) rp275 rp276 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (24125411885910063547/512000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3290057/1048576) (3313719/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6449/2048) (11831/1048576) (by norm_num) hx29
  have hc29r : (-625034907/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999133619/5000000000) := cos_encl2 _ (6449/2048) (isub (-625034907/625000000) (-4999133619/5000000000) (imul_py (-1249966391/1250000000) (-4999547311/5000000000) pt274.1 hd29.1 (by norm_num)) (imul_nx (-103423/1250000000) (103423/1250000000) pt274.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-37231359/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (617191/156250000) := sin_encl2 _ (6449/2048) (iadd (-37231359/2000000000) (617191/156250000) (imul_py (-3666531/500000000) (-73325951/10000000000) pt274.2 hd29.1 (by norm_num)) (imul_nx (-4513047/400000000) (4513047/400000000) pt274.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-625034907/625000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-4999133619/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-37231359/2000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (617191/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-677167147/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1336327463/10000000000) := imul_px (-677167147/5000000000) (-1336327463/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-12605223/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (5349353/10000000000) := imul_px (-12605223/5000000000) (5349353/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-348628231/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (16181397/250000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (61502097/200000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (103044731/250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-131473851/5000000000) (141630219/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (43031197433/10000000000) (721313117/125000000) hT hI29 (by norm_num)
  have e3 := icmul (-19637847263/5000000000) (-38753496427/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (698511041/2000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (1193323947/625000000) := iadd (698511041/2000000000) (1193323947/625000000) (iadd (42768249731/10000000000) (57846679579/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2440397617/5000000000) (113269779/125000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1674476879/10000000000) (-19332019/156250000) hM hI29 (by norm_num)
  have f3 := icmul (-365551467/5000000000) (155131237/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-759735451/2000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (11467162133/10000000000) := isub (-759735451/2000000000) (11467162133/10000000000) (isub (-1821773009/5000000000) (10736059199/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (153/256) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (25/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (268831501/5000000000) (550198307/10000000000) hM hr29 (by norm_num)
  have u2 := imul_px (-88236561/2500000000) (37445471/5000000000) hT hi29 (by norm_num)
  have hY := iadd (92358379/5000000000) (625089249/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4740170029/2500000000) (-9349887841/5000000000) hT hr29 (by norm_num)
  have v2 := imul_nx (-86927/400000000) (640109/625000000) hM hi29 (by norm_num)
  have hYI := isub (-948546093/500000000) (-18697602507/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-477783203/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490606994629/2500000000) (-1960543647407/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1311882019/500000000) (175/64) hT h2s (by norm_num)
  have g1 := imul_nx (65498207961/2500000000) (265778351081/10000000000) hw hr29 (by norm_num)
  have g2 := imul_px (-34467407/5000000000) (7313569/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (26192389703/1000000000) (265792978219/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-925814459/2500000000) (-175310397/500000000) hwi hr29 (by norm_num)
  have g4 := imul_nx (-262443/2500000) (4947368459/10000000000) hw hi29 (by norm_num)
  have hZI := isub (-1730125259/2000000000) (-122821797/500000000) g3 g4 (by norm_num)
  have hPR2 : (245791591/625000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (19764597699/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1381316469/2500000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (1047278217/500000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (245791591/625000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1381316469/2500000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (19/32) (153/256) (14) (2272069/16777216) (245791591/625000000) (1381316469/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (153/256) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-103/256) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5543417/8388608) := rpow_mid 2 (by norm_num) rp69 rp70 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt244.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt244.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt244.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt244.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3180489551/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6335037607/10000000000) := imul_px (-3180489551/5000000000) (-6335037607/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1821694883/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-893037441/5000000000) := imul_px (-1821694883/10000000000) (-893037441/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1819510449/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3664962393/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1821694883/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-893037441/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8700927/16777216) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt245.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt245.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt245.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt245.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4910728683/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-152418333/312500000) := imul_px (-4910728683/10000000000) (-152418333/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1660576337/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1703605571/10000000000) := imul_nn (1660576337/10000000000) (1703605571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-254341557/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1212424263/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-80559273/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-82469311/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1831619/4194304) := rpow_mid 4 (by norm_num) rp73 rp74 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt246.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt246.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt246.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt246.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3682275801/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (465532811/1250000000) := imul_nn (3682275801/10000000000) (465532811/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (567018049/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2315877569/10000000000) := imul_nn (567018049/2500000000) (2315877569/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (150660501/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (100473529/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (42139073/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1116704129/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6411745/16777216) := rpow_mid 5 (by norm_num) rp75 rp76 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt247.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt247.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt247.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt247.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-824203833/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-813857579/2500000000) := imul_px (-824203833/2500000000) (-813857579/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1968132551/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-480234039/2500000000) := imul_px (-1968132551/10000000000) (-480234039/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-221561829/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-743592091/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (138821099/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (156236051/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5749805/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt248.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt248.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt248.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt248.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (849266949/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1711624751/5000000000) := imul_nn (849266949/2500000000) (1711624751/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-206392589/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-8182421/500000000) := imul_px (-206392589/10000000000) (-8182421/500000000) hp6 hs6 (by norm_num)
  have hS6 : (3923157/15625000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2679657411/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-6757149/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (74411841/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2621875/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt249.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt249.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt249.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt249.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-40121421/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1557982807/10000000000) := imul_px (-40121421/250000000) (-1557982807/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (665435179/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1351358069/5000000000) := imul_nn (665435179/2500000000) (1351358069/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (22649091/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (280418651/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1297084613/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (142576991/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4841531/16777216) := rpow_mid 8 (by norm_num) rp81 rp82 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt250.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt250.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt250.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt250.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-490009897/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-29919453/156250000) := imul_px (-490009897/2500000000) (-29919453/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-2145049853/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2100913893/10000000000) := imul_px (-2145049853/10000000000) (-2100913893/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-263518987/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-198292597/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (449119373/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (750625927/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4512437/16777216) := rpow_mid 9 (by norm_num) rp83 rp84 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt251.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt251.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt251.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt251.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1045573789/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (426684313/2000000000) := imul_nn (1045573789/5000000000) (426684313/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1669009923/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1623932183/10000000000) := imul_px (-1669009923/10000000000) (-1623932183/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (103707163/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1340251177/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-24397811/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-54581641/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4237053/16777216) := rpow_mid 10 (by norm_num) rp85 rp86 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt252.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt252.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt252.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt252.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1707009877/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1750985593/10000000000) := imul_nn (1707009877/10000000000) (1750985593/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (450917473/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (369403531/2000000000) := imul_nn (450917473/2500000000) (369403531/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2744081507/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (309123677/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (291889671/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (973711399/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4002445/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt253.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt253.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt253.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt253.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1315042159/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-317625669/2500000000) := imul_px (-1315042159/10000000000) (-317625669/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1971934973/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1005839661/5000000000) := imul_nn (1971934973/10000000000) (1005839661/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (357259837/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (910367047/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (511142863/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2985390721/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3799625/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt254.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt254.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt254.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt254.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2212789057/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-436606409/2000000000) := imul_px (-2212789057/10000000000) (-436606409/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-519675447/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-59756281/1250000000) := imul_px (-519675447/10000000000) (-59756281/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-783749709/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-362297951/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (509009717/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2507340473/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1811069/8388608) := rpow_mid 13 (by norm_num) rp91 rp92 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt255.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt255.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt255.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt255.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-504886651/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-464403039/10000000000) := imul_px (-504886651/10000000000) (-464403039/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2107463823/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2078171943/10000000000) := imul_px (-2107463823/10000000000) (-2078171943/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-32215909/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-82670099/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-14284991/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (42916853/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3465211/16777216) := rpow_mid 14 (by norm_num) rp93 rp94 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt256.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt256.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt256.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt256.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1467407331/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (94253979/625000000) := imul_nn (1467407331/10000000000) (94253979/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1438055167/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-174609229/1250000000) := imul_px (-1438055167/10000000000) (-174609229/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (178770971/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (340681337/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-754740061/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-483852651/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (207827/1048576) := rpow_mid 15 (by norm_num) rp95 rp96 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt257.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt257.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (383313173/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (486071223/2500000000) := imul_nn (383313173/2000000000) (486071223/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (95279671/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (105039193/2500000000) := imul_nn (95279671/2500000000) (105039193/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (523834209/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1312823783/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-564180719/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-54754853/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1599707/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt258.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt258.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt258.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt258.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (165349921/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2710263/31250000) := imul_nn (165349921/2000000000) (2710263/31250000) hp16 hc16 (by norm_num)
  have hi16 : (1680092049/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (342835909/2000000000) := imul_nn (1680092049/10000000000) (342835909/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2922086441/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1746465863/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (551730611/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (233326203/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3085565/16777216) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt259.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-176977189/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-668576239/10000000000) := imul_px (-176977189/2500000000) (-668576239/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1678767197/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1710465153/10000000000) := imul_nn (1678767197/10000000000) (1710465153/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (442835537/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2824355487/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (139406113/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (359637021/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (368557/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2981939/16777216) := rpow_mid 18 (by norm_num) rp101 rp102 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt260.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt260.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt260.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt260.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-413404573/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1622090697/10000000000) := imul_px (-413404573/2500000000) (-1622090697/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (161124331/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (683977237/10000000000) := imul_nn (161124331/2500000000) (683977237/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (560559393/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (120226479/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (718748783/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (712214681/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2854101/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1443561/8388608) := rpow_mid 19 (by norm_num) rp103 rp104 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt261.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt261.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt261.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt261.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-804785719/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-789453287/5000000000) := imul_px (-804785719/5000000000) (-789453287/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-160161867/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-301019217/5000000000) := imul_px (-160161867/2500000000) (-301019217/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-209802409/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-47080223/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (139646729/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2959034971/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2767379/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1399979/8388608) := rpow_mid 20 (by norm_num) rp105 rp106 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt262.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt262.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt262.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt262.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-786942987/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-93541567/1250000000) := imul_px (-786942987/10000000000) (-93541567/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-297469469/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-363654513/2500000000) := imul_px (-297469469/2000000000) (-363654513/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-229494379/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-14062179/125000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (747000319/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1504416919/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (335917/2097152) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2719491/16777216) := rpow_mid 21 (by norm_num) rp107 rp108 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt263.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt263.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt263.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt263.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (152454357/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (340805829/10000000000) := imul_nn (152454357/5000000000) (340805829/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-397846457/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1565976611/10000000000) := imul_px (-397846457/2500000000) (-1565976611/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-765523159/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-784168491/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-844385509/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-15389923/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1306587/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2644923/16777216) := rpow_mid 22 (by norm_num) rp109 rp110 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt264.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt264.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt264.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt264.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1162652493/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (74891093/625000000) := imul_nn (1162652493/10000000000) (74891093/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-524559729/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-506118719/5000000000) := imul_px (-524559729/5000000000) (-506118719/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-14735753/400000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (414088997/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1893504967/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-107379713/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1272111/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2575581/16777216) := rpow_mid 23 (by norm_num) rp111 rp112 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (89858560987178491651/2048000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238597/524288) (3249467/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (99/16) (5435/524288) (by norm_num) hx23
  have hc23r : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982080279/5000000000) := cos_encl2 _ (99/16) (isub (9943817637/10000000000) (4982080279/5000000000) (imul_nn (2488430417/2500000000) (9954256527/10000000000) pt265.1 hd23.1 (by norm_num)) (imul_nx (-9904031/10000000000) (9904031/10000000000) pt265.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26629753/312500000) := sin_encl2 _ (99/16) (iadd (-264645959/2500000000) (-26629753/312500000) (imul_py (-477696817/5000000000) (-477671149/5000000000) pt265.2 hd23.1 (by norm_num)) (imul_px (-51595101/5000000000) (51595101/5000000000) pt265.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4982080279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-26629753/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1507954573/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (764831979/5000000000) := imul_nn (1507954573/10000000000) (764831979/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-81255091/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-129226691/10000000000) := imul_px (-81255091/5000000000) (-129226691/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (284890187/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (388750591/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2056015149/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1203023821/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2479911/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1255447/8388608) := rpow_mid 24 (by norm_num) rp242 rp243 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (182156511393999056317/4096000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2091/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (1/2) (43/4096) (by norm_num) hx24
  have hc24r : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8826155937/10000000000) := cos_encl2 _ (1/2) (isub (34082077/39062500) (8826155937/10000000000) (imul_nn (877534203/1000000000) (8775825619/10000000000) pt266.1 hd24.1 (by norm_num)) (imul_px (-25165159/5000000000) (25165159/5000000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (152699513/312500000) := sin_encl2 _ (1/2) (iadd (4701862171/10000000000) (152699513/312500000) (imul_nn (5992489/12500000) (4794255387/10000000000) pt266.2 hd24.1 (by norm_num)) (imul_px (-92129029/10000000000) (92129029/10000000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8826155937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (152699513/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (5158723/40000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (660465419/5000000000) := imul_nn (5158723/40000000) (660465419/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (347501031/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (73130091/1000000000) := imul_nn (347501031/5000000000) (73130091/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (1214620749/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3264683793/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1361013087/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-471722911/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1209877/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (306297/2097152) := rpow_mid 25 (by norm_num) rp277 rp278 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (23062038206739564019/512000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (278031/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1097/1024) (2801/262144) (by norm_num) hx25
  have hc25r : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (30523283/62500000) := cos_encl2 _ (1097/1024) (isub (4695862573/10000000000) (30523283/62500000) (imul_nn (4789657211/10000000000) (2394965321/5000000000) pt42.1 hd25.1 (by norm_num)) (imul_px (-46897319/5000000000) (46897319/5000000000) pt42.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829367107/10000000000) := sin_encl2 _ (1097/1024) (iadd (1745301101/2000000000) (8829367107/10000000000) (imul_nn (8777685757/10000000000) (1755637371/2000000000) pt42.2 hd25.1 (by norm_num)) (imul_px (-12795063/2500000000) (12795063/2500000000) pt42.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (30523283/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8829367107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (677277579/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (11145103/156250000) := imul_nn (677277579/10000000000) (11145103/156250000) hp25 hc25 (by norm_num)
  have hi25 : (314652869/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1289562539/10000000000) := imul_nn (314652869/2500000000) (1289562539/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3106519077/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (795594077/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-102401611/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (204459907/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2363331/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1196803/8388608) := rpow_mid 26 (by norm_num) rp279 rp280 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (186744319269723119229/4096000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687337/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1659/1024) (11479/1048576) (by norm_num) hx26
  have hc26r : (-602347827/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47954997/1250000000) := cos_encl2 _ (1659/1024) (isub (-602347827/10000000000) (-47954997/1250000000) (imul_py (-493008673/10000000000) (-49297913/1000000000) pt267.1 hd26.1 (by norm_num)) (imul_px (-54669577/5000000000) (54669577/5000000000) pt267.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1247730521/1250000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249154601/1250000000) := sin_encl2 _ (1659/1024) (iadd (1247730521/1250000000) (1249154601/1250000000) (imul_nn (9987241247/10000000000) (9987839729/10000000000) pt267.2 hd26.1 (by norm_num)) (imul_nx (-5397079/10000000000) (5397079/10000000000) pt267.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602347827/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47954997/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1247730521/1250000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1249154601/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-42968493/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-27020819/5000000000) := imul_px (-42968493/5000000000) (-27020819/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (351524379/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1425735449/10000000000) := imul_nn (351524379/2500000000) (1425735449/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3020582091/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3923928747/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (260739181/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2243575077/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1578768207/10000000000) (-150439147/1250000000) hM hS26 (by norm_num)
  have e2 := imul_nn (18243148971/10000000000) (15705025539/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (-558590409/2500000000) (-351270647/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (1803752391/1250000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (14400727657/5000000000) := iadd (1803752391/1250000000) (14400727657/5000000000) (iadd (4166095191/2500000000) (15103268951/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4226823821/1000000000) (27467501229/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-90268841/1000000000) (-519441337/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (4569816927/1250000000) (18534560837/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (5718557873/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (4819788863/2500000000) := isub (5718557873/10000000000) (4819788863/2500000000) (isub (42787679547/10000000000) (13959422717/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (153/256) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (25/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4306443/2000000000) (3457621/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (9838048257/5000000000) (9980148143/5000000000) hT hi26 (by norm_num)
  have hY := iadd (19697628729/10000000000) (1249679531/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-300779451/2500000000) (-7562267/100000000) hT hr26 (by norm_num)
  have v2 := imul_py (-143408937/2500000000) (-560241979/10000000000) hM hi26 (by norm_num)
  have hYI := isub (-25715033/400000000) (-22823869/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1210174561/5000000000) (-2381286621/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981210174561/5000000000) (-1960536018013/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6832718849/2500000000) (91/32) hT h2s (by norm_num)
  have g1 := imul_nx (10595057777/10000000000) (16864449007/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (9607469/25000000) (253402199/625000000) hwi hi26 (by norm_num)
  have hZ := iadd (14438045377/10000000000) (20918884191/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-30547913/1250000000) (-147700527/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-279789225759/10000000000) (-55134096499/2000000000) hw hi26 (by norm_num)
  have hZI := isub (275426099191/10000000000) (17477595327/625000000) g3 g4 (by norm_num)
  have hPR2 : (2239429333/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (1188730541/625000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6692629307/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (4099376061/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2239429333/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6692629307/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (153/256) (77/128) (14) (1196803/8388608) (2239429333/5000000000) (6692629307/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c89
end EM

#print axioms EM.RB2_H_c89.tile0
#print axioms EM.RB2_H_c89.tile1
#print axioms EM.RB2_H_c89.tile2
#print axioms EM.RB2_H_c89.tile3
#print axioms EM.RB2_H_c89.tile4
#print axioms EM.RB2_H_c89.tile5
#print axioms EM.RB2_H_c89.tile6
#print axioms EM.RB2_H_c89.tile7
#print axioms EM.RB2_H_c89.tile8
#print axioms EM.RB2_H_c89.tile9
