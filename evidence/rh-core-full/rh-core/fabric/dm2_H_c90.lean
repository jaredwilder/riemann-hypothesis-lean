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
namespace RB2_H_c90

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

theorem pt0 : ((-4815545859/5000000000) ≤ Real.cos (437/128) ∧ Real.cos (437/128) ≤ (-9631091717/10000000000)) ∧ ((-2691109869/10000000000) ≤ Real.sin (437/128) ∧ Real.sin (437/128) ≤ (-672777467/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (155/256) 155 256 (11026953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 154 256 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4716484989/5000000000) ≤ Real.cos (5741/2048) ∧ Real.cos (5741/2048) ≤ (-9432969977/10000000000)) ∧ ((3319499571/10000000000) ≤ Real.sin (5741/2048) ∧ Real.sin (5741/2048) ≤ (829874893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (155/256) 155 256 (4313281/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 154 256 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1710335579/2000000000) ≤ Real.cos (279/512) ∧ Real.cos (279/512) ≤ (1068959737/1250000000)) ∧ ((5183512821/10000000000) ≤ Real.sin (279/512) ∧ Real.sin (279/512) ≤ (2591756411/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (155/256) 155 256 (3623775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 154 256 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2163421049/2500000000) ≤ Real.cos (7509/2048) ∧ Real.cos (7509/2048) ≤ (-1730736839/2000000000)) ∧ ((-1252840519/2500000000) ≤ Real.sin (7509/2048) ∧ Real.sin (7509/2048) ≤ (-200454483/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (155/256) 155 256 (3165813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 154 256 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9978293707/10000000000) ≤ Real.cos (12733/2048) ∧ Real.cos (12733/2048) ≤ (2494573427/2500000000)) ∧ ((-5268197/80000000) ≤ Real.sin (12733/2048) ∧ Real.sin (12733/2048) ≤ (-41157789/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (155/256) 155 256 (2834937/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 154 256 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-496900953/1000000000) ≤ Real.cos (2141/1024) ∧ Real.cos (2141/1024) ≤ (-4969009529/10000000000)) ∧ ((4339036307/5000000000) ≤ Real.sin (2141/1024) ∧ Real.sin (2141/1024) ≤ (1735614523/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (155/256) 155 256 (2582315/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 154 256 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (155/256) 155 256 (1190877/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 154 256 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3898092259/5000000000) ≤ Real.cos (5741/1024) ∧ Real.cos (5741/1024) ≤ (7796184519/10000000000)) ∧ ((-6262547961/10000000000) ≤ Real.sin (5741/1024) ∧ Real.sin (5741/1024) ≤ (-156563699/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (155/256) 155 256 (4435633/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 154 256 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (155/256) 155 256 (4161509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 154 256 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1328099037/2500000000) ≤ Real.cos (1091/512) ∧ Real.cos (1091/512) ≤ (-5312396147/10000000000)) ∧ ((8472216189/10000000000) ≤ Real.sin (1091/512) ∧ Real.sin (1091/512) ≤ (847221619/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (155/256) 155 256 (3928157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 154 256 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (155/256) 155 256 (465821/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 154 256 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2421833307/10000000000) ≤ Real.cos (4575/1024) ∧ Real.cos (4575/1024) ≤ (-1210916653/5000000000)) ∧ ((-4851152529/5000000000) ≤ Real.sin (4575/1024) ∧ Real.sin (4575/1024) ≤ (-9702305057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (155/256) 155 256 (3550273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 154 256 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((7121063337/10000000000) ≤ Real.cos (5637/1024) ∧ Real.cos (5637/1024) ≤ (3560531669/5000000000)) ∧ ((-7020716271/10000000000) ≤ Real.sin (5637/1024) ∧ Real.sin (5637/1024) ≤ (-702071627/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (155/256) 155 256 (3394493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 154 256 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2456410533/2500000000) ≤ Real.cos (383/2048) ∧ Real.cos (383/2048) ≤ (9825642133/10000000000)) ∧ ((232404439/1250000000) ≤ Real.sin (383/2048) ∧ Real.sin (383/2048) ≤ (1859235513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (155/256) 155 256 (3255615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 154 256 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (155/256) 155 256 (782713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1582475/8388608) :=
  rpow_hi 16 (by norm_num) (77/128) 154 256 (1582475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3589959921/10000000000) ≤ Real.cos (3969/2048) ∧ Real.cos (3969/2048) ≤ (-44874499/125000000)) ∧ ((9333391011/10000000000) ≤ Real.sin (3969/2048) ∧ Real.sin (3969/2048) ≤ (2333347753/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (155/256) 155 256 (3018013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3051605/16777216) :=
  rpow_hi 17 (by norm_num) (77/128) 154 256 (3051605/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9193827189/10000000000) ≤ Real.cos (2803/1024) ∧ Real.cos (2803/1024) ≤ (-2298456797/2500000000)) ∧ ((983410571/2500000000) ≤ Real.sin (2803/1024) ∧ Real.sin (2803/1024) ≤ (786728457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (155/256) 155 256 (1457677/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2948461/16777216) :=
  rpow_hi 18 (by norm_num) (77/128) 154 256 (2948461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2346239927/2500000000) ≤ Real.cos (1789/512) ∧ Real.cos (1789/512) ≤ (-9384959707/10000000000)) ∧ ((-3452901867/10000000000) ≤ Real.sin (1789/512) ∧ Real.sin (1789/512) ≤ (-1726450933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (155/256) 155 256 (1410731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1427053/8388608) :=
  rpow_hi 19 (by norm_num) (77/128) 154 256 (1427053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4802706029/10000000000) ≤ Real.cos (8625/2048) ∧ Real.cos (8625/2048) ≤ (-1200676507/2500000000)) ∧ ((-8771203727/10000000000) ≤ Real.sin (8625/2048) ∧ Real.sin (8625/2048) ≤ (-4385601863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (155/256) 155 256 (170949/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (345923/2097152) :=
  rpow_hi 20 (by norm_num) (77/128) 154 256 (345923/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((903282969/5000000000) ≤ Real.cos (10023/2048) ∧ Real.cos (10023/2048) ≤ (1806565939/10000000000)) ∧ ((-1229432793/1250000000) ≤ Real.sin (10023/2048) ∧ Real.sin (10023/2048) ≤ (-9835462343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (155/256) 155 256 (1327783/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2687341/16777216) :=
  rpow_hi 21 (by norm_num) (77/128) 154 256 (2687341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2581811/16777216) ≤ (((22:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (155/256) 155 256 (2581811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2613179/16777216) :=
  rpow_hi 22 (by norm_num) (77/128) 154 256 (2613179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2513251/16777216) ≤ (((23:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (155/256) 155 256 (2513251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2544227/16777216) :=
  rpow_hi 23 (by norm_num) (77/128) 154 256 (2544227/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 156 256 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((2:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5513479/8388608) :=
  rpow_hi 2 (by norm_num) (155/256) 155 256 (5513479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 156 256 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((3:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (8626567/16777216) :=
  rpow_hi 3 (by norm_num) (155/256) 155 256 (8626567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 156 256 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((4:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (7247555/16777216) :=
  rpow_hi 4 (by norm_num) (155/256) 155 256 (7247555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 156 256 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (6331631/16777216) :=
  rpow_hi 5 (by norm_num) (155/256) 155 256 (6331631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 156 256 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((6:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5669879/16777216) :=
  rpow_hi 6 (by norm_num) (155/256) 155 256 (5669879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 156 256 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((7:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (5164635/16777216) :=
  rpow_hi 7 (by norm_num) (155/256) 155 256 (5164635/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 156 256 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (4763513/16777216) :=
  rpow_hi 8 (by norm_num) (155/256) 155 256 (4763513/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 156 256 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((9:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2217819/8388608) :=
  rpow_hi 9 (by norm_num) (155/256) 155 256 (2217819/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 156 256 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((10:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2080757/8388608) :=
  rpow_hi 10 (by norm_num) (155/256) 155 256 (2080757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 156 256 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((11:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1964081/8388608) :=
  rpow_hi 11 (by norm_num) (155/256) 155 256 (1964081/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 156 256 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((12:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (3726573/16777216) :=
  rpow_hi 12 (by norm_num) (155/256) 155 256 (3726573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 156 256 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1775139/8388608) :=
  rpow_hi 13 (by norm_num) (155/256) 155 256 (1775139/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 156 256 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((14:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1697249/8388608) :=
  rpow_hi 14 (by norm_num) (155/256) 155 256 (1697249/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 156 256 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (813905/4194304) :=
  rpow_hi 15 (by norm_num) (155/256) 155 256 (813905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 156 256 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((16:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (3130857/16777216) :=
  rpow_hi 16 (by norm_num) (155/256) 155 256 (3130857/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 156 256 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((17:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (1509009/8388608) :=
  rpow_hi 17 (by norm_num) (155/256) 155 256 (1509009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (39/64) 156 256 (2882623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((18:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2915359/16777216) :=
  rpow_hi 18 (by norm_num) (155/256) 155 256 (2915359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (39/64) 156 256 (697299/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((19:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2821467/16777216) :=
  rpow_hi 19 (by norm_num) (155/256) 155 256 (2821467/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (39/64) 156 256 (2703363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((20:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2735189/16777216) :=
  rpow_hi 20 (by norm_num) (155/256) 155 256 (2735189/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (2624171/16777216) ≤ (((21:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (39/64) 156 256 (2624171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((21:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (2655571/16777216) :=
  rpow_hi 21 (by norm_num) (155/256) 155 256 (2655571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2550825/16777216) ≤ (((22:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (39/64) 156 256 (2550825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((22:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (322727/2097152) :=
  rpow_hi 22 (by norm_num) (155/256) 155 256 (322727/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-9619172593/10000000000) ≤ Real.cos (7001/2048) ∧ Real.cos (7001/2048) ≤ (-601198287/625000000)) ∧ ((-2733407881/10000000000) ≤ Real.sin (7001/2048) ∧ Real.sin (7001/2048) ≤ (-68335197/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-9457029491/10000000000) ≤ Real.cos (1439/512) ∧ Real.cos (1439/512) ≤ (-945702949/1000000000)) ∧ ((1625161009/5000000000) ≤ Real.sin (1439/512) ∧ Real.sin (1439/512) ≤ (3250322019/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((425161067/500000000) ≤ Real.cos (1135/2048) ∧ Real.cos (1135/2048) ≤ (8503221341/10000000000)) ∧ ((5262625469/10000000000) ≤ Real.sin (1135/2048) ∧ Real.sin (1135/2048) ≤ (526262547/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-8599352951/10000000000) ≤ Real.cos (7531/2048) ∧ Real.cos (7531/2048) ≤ (-171987059/200000000)) ∧ ((-5104030647/10000000000) ≤ Real.sin (7531/2048) ∧ Real.sin (7531/2048) ≤ (-2552015323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-507877699/1000000000) ≤ Real.cos (1077/512) ∧ Real.cos (1077/512) ≤ (-5078776989/10000000000)) ∧ ((4307145931/5000000000) ≤ Real.sin (1077/512) ∧ Real.sin (1077/512) ≤ (8614291863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-3370452587/5000000000) ≤ Real.cos (1017/256) ∧ Real.cos (1017/256) ≤ (-6740905173/10000000000)) ∧ ((-7386487491/10000000000) ≤ Real.sin (1017/256) ∧ Real.sin (1017/256) ≤ (-738648749/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((3438427811/5000000000) ≤ Real.cos (13/16) ∧ Real.cos (13/16) ≤ (6876855623/10000000000)) ∧ ((907510819/1250000000) ≤ Real.sin (13/16) ∧ Real.sin (13/16) ≤ (7260086553/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-5444120667/10000000000) ≤ Real.cos (1099/512) ∧ Real.cos (1099/512) ≤ (-2722060333/5000000000)) ∧ ((1048522399/1250000000) ≤ Real.sin (1099/512) ∧ Real.sin (1099/512) ≤ (8388179193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-4876022121/5000000000) ≤ Real.cos (6891/2048) ∧ Real.cos (6891/2048) ≤ (-9752044241/10000000000)) ∧ ((-276632459/1250000000) ≤ Real.sin (6891/2048) ∧ Real.sin (6891/2048) ≤ (-2213059671/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-1127838423/5000000000) ≤ Real.cos (9185/2048) ∧ Real.cos (9185/2048) ≤ (-451135369/2000000000)) ∧ ((-974227499/1000000000) ≤ Real.sin (9185/2048) ∧ Real.sin (9185/2048) ≤ (-9742274989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((7240000567/10000000000) ≤ Real.cos (11309/2048) ∧ Real.cos (11309/2048) ≤ (905000071/1250000000)) ∧ ((-1379599823/2000000000) ≤ Real.sin (11309/2048) ∧ Real.sin (11309/2048) ≤ (-3448999557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((1958288793/2000000000) ≤ Real.cos (419/2048) ∧ Real.cos (419/2048) ≤ (4895721983/5000000000)) ∧ ((507913937/2500000000) ≤ Real.sin (419/2048) ∧ Real.sin (419/2048) ≤ (2031655749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((2232662073/5000000000) ≤ Real.cos (2269/2048) ∧ Real.cos (2269/2048) ≤ (4465324147/10000000000)) ∧ ((8947674573/10000000000) ≤ Real.sin (2269/2048) ∧ Real.sin (2269/2048) ≤ (4473837287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-9267063939/10000000000) ≤ Real.cos (5645/2048) ∧ Real.cos (5645/2048) ≤ (-4633531969/5000000000)) ∧ ((1878930943/5000000000) ≤ Real.sin (5645/2048) ∧ Real.sin (5645/2048) ≤ (3757861887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((500773031/2500000000) ≤ Real.cos (629/128) ∧ Real.cos (629/128) ≤ (16024737/80000000)) ∧ ((-4898663643/5000000000) ≤ Real.sin (629/128) ∧ Real.sin (629/128) ≤ (-1959465457/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((7532837443/10000000000) ≤ Real.cos (5699/1024) ∧ Real.cos (5699/1024) ≤ (1883209361/2500000000)) ∧ ((-6576956747/10000000000) ≤ Real.sin (5699/1024) ∧ Real.sin (5699/1024) ≤ (-3288478373/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((4977128263/5000000000) ≤ Real.cos (99/16) ∧ Real.cos (99/16) ≤ (9954256527/10000000000)) ∧ ((-477696817/5000000000) ≤ Real.sin (99/16) ∧ Real.sin (99/16) ≤ (-955393633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((4387912809/5000000000) ≤ Real.cos (1/2) ∧ Real.cos (1/2) ≤ (8775825619/10000000000)) ∧ ((2397127693/5000000000) ≤ Real.sin (1/2) ∧ Real.sin (1/2) ≤ (4794255387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (2449315/16777216) ≤ (((24:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (155/256) 155 256 (2449315/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((24:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (619979/4194304) :=
  rpow_hi 24 (by norm_num) (77/128) 154 256 (619979/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2389519/16777216) ≤ (((25:ℕ)):ℝ)^(-((155/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (155/256) 155 256 (2389519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((25:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2419759/16777216) :=
  rpow_hi 25 (by norm_num) (77/128) 154 256 (2419759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (77583/524288) ≤ (((23:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (39/64) 156 256 (77583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((23:ℕ)):ℝ)^(-((155/256):ℝ)) ≤ (314157/2097152) :=
  rpow_hi 23 (by norm_num) (155/256) 155 256 (314157/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-1931128649/2000000000) ≤ Real.cos (6973/2048) ∧ Real.cos (6973/2048) ≤ (-2413910811/2500000000)) ∧ ((-325205549/1250000000) ≤ Real.sin (6973/2048) ∧ Real.sin (6973/2048) ≤ (-2601644391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (157/256) 157 256 (5483701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 156 256 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9385021229/10000000000) ≤ Real.cos (357/128) ∧ Real.cos (357/128) ≤ (-2346255307/2500000000)) ∧ ((1726367323/5000000000) ≤ Real.sin (357/128) ∧ Real.sin (357/128) ≤ (3452734647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (157/256) 157 256 (4276419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 156 256 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((8646378809/10000000000) ≤ Real.cos (539/1024) ∧ Real.cos (539/1024) ≤ (864637881/1000000000)) ∧ ((5023955959/10000000000) ≤ Real.sin (539/1024) ∧ Real.sin (539/1024) ≤ (125598899/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (157/256) 157 256 (896185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 156 256 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-1094623517/1250000000) ≤ Real.cos (3733/1024) ∧ Real.cos (3733/1024) ≤ (-1751397627/2000000000)) ∧ ((-2414288653/5000000000) ≤ Real.sin (3733/1024) ∧ Real.sin (3733/1024) ≤ (-965715461/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (157/256) 157 256 (195391/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 156 256 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((1992024091/2000000000) ≤ Real.cos (12685/2048) ∧ Real.cos (12685/2048) ≤ (1245015057/1250000000)) ∧ ((-223047153/2500000000) ≤ Real.sin (12685/2048) ∧ Real.sin (12685/2048) ≤ (-892188611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (157/256) 157 256 (1397765/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 156 256 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-948558349/2000000000) ≤ Real.cos (4229/2048) ∧ Real.cos (4229/2048) ≤ (-74106121/156250000)) ∧ ((352149801/400000000) ≤ Real.sin (4229/2048) ∧ Real.sin (4229/2048) ≤ (4401872513/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (157/256) 157 256 (5086709/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 156 256 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-3519056191/5000000000) ≤ Real.cos (2013/512) ∧ Real.cos (2013/512) ≤ (-7038112381/10000000000)) ∧ ((-7103870361/10000000000) ≤ Real.sin (2013/512) ∧ Real.sin (2013/512) ≤ (-177596759/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (157/256) 157 256 (4686747/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 156 256 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((7612559333/10000000000) ≤ Real.cos (11423/2048) ∧ Real.cos (11423/2048) ≤ (3806279667/5000000000)) ∧ ((-6484515433/10000000000) ≤ Real.sin (11423/2048) ∧ Real.sin (11423/2048) ≤ (-810564429/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (157/256) 157 256 (2180071/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 156 256 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((719933489/1000000000) ≤ Real.cos (1571/2048) ∧ Real.cos (1571/2048) ≤ (7199334891/10000000000)) ∧ ((1388086123/2000000000) ≤ Real.sin (1571/2048) ∧ Real.sin (1571/2048) ≤ (867553827/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (157/256) 157 256 (2043659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 156 256 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (157/256) 157 256 (1927627/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 156 256 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-9849283549/10000000000) ≤ Real.cos (3395/1024) ∧ Real.cos (3395/1024) ≤ (-2462320887/2500000000)) ∧ ((-864814083/5000000000) ≤ Real.sin (3395/1024) ∧ Real.sin (3395/1024) ≤ (-345925633/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (157/256) 157 256 (3654921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 156 256 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-85852543/312500000) ≤ Real.cos (9081/2048) ∧ Real.cos (9081/2048) ≤ (-21978251/80000000)) ∧ ((-9615219449/10000000000) ≤ Real.sin (9081/2048) ∧ Real.sin (9081/2048) ≤ (-1201902431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (157/256) 157 256 (1739919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 156 256 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((859179907/1250000000) ≤ Real.cos (11203/2048) ∧ Real.cos (11203/2048) ≤ (6873439257/10000000000)) ∧ ((-7263321059/10000000000) ≤ Real.sin (11203/2048) ∧ Real.sin (11203/2048) ≤ (-3631660529/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (157/256) 157 256 (3325223/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 156 256 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((9886393539/10000000000) ≤ Real.cos (309/2048) ∧ Real.cos (309/2048) ≤ (494319677/500000000)) ∧ ((1503071117/10000000000) ≤ Real.sin (309/2048) ∧ Real.sin (309/2048) ≤ (751535559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (157/256) 157 256 (3187461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 156 256 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((247386531/500000000) ≤ Real.cos (2157/2048) ∧ Real.cos (2157/2048) ≤ (4947730621/10000000000)) ∧ ((8690222189/10000000000) ≤ Real.sin (2157/2048) ∧ Real.sin (2157/2048) ≤ (869022219/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (157/256) 157 256 (765941/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 156 256 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (157/256) 157 256 (2951945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 156 256 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((-9037379757/10000000000) ≤ Real.cos (691/256) ∧ Real.cos (691/256) ≤ (-2259344939/2500000000)) ∧ ((53510757/125000000) ≤ Real.sin (691/256) ∧ Real.sin (691/256) ≤ (4280860561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (157/256) 157 256 (712565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 156 256 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-4756322571/5000000000) ≤ Real.cos (1769/512) ∧ Real.cos (1769/512) ≤ (-9512645141/10000000000)) ∧ ((-1541880541/5000000000) ≤ Real.sin (1769/512) ∧ Real.sin (1769/512) ≤ (-3083761081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (157/256) 157 256 (2757299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 156 256 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (79/128) 158 256 (5468873/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((2:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (10967407/16777216) :=
  rpow_hi 2 (by norm_num) (157/256) 157 256 (10967407/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (79/128) 158 256 (8516213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((3:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (8552843/16777216) :=
  rpow_hi 3 (by norm_num) (157/256) 157 256 (8552843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (79/128) 158 256 (891345/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((4:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (7169485/16777216) :=
  rpow_hi 4 (by norm_num) (157/256) 157 256 (7169485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (79/128) 158 256 (3106663/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((5:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (6252517/16777216) :=
  rpow_hi 5 (by norm_num) (157/256) 157 256 (6252517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (79/128) 158 256 (86751/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((6:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (5591065/16777216) :=
  rpow_hi 6 (by norm_num) (157/256) 157 256 (5591065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (79/128) 158 256 (2524095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((7:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (2543357/8388608) :=
  rpow_hi 7 (by norm_num) (157/256) 157 256 (2543357/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (79/128) 158 256 (36319/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((8:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (146461/524288) :=
  rpow_hi 8 (by norm_num) (157/256) 157 256 (146461/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (79/128) 158 256 (4322879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((9:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (4360147/16777216) :=
  rpow_hi 9 (by norm_num) (157/256) 157 256 (4360147/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (79/128) 158 256 (4050719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((10:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (4087323/16777216) :=
  rpow_hi 10 (by norm_num) (157/256) 157 256 (4087323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (79/128) 158 256 (3819311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((11:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3855259/16777216) :=
  rpow_hi 11 (by norm_num) (157/256) 157 256 (3855259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (79/128) 158 256 (3619615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((12:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1827463/8388608) :=
  rpow_hi 12 (by norm_num) (157/256) 157 256 (1827463/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (79/128) 158 256 (1722573/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((13:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3479843/16777216) :=
  rpow_hi 13 (by norm_num) (157/256) 157 256 (3479843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (79/128) 158 256 (205695/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((14:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (831307/4194304) :=
  rpow_hi 14 (by norm_num) (157/256) 157 256 (831307/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (79/128) 158 256 (385/2048) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((15:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1593733/8388608) :=
  rpow_hi 15 (by norm_num) (157/256) 157 256 (1593733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (79/128) 158 256 (3030761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((16:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (3063769/16777216) :=
  rpow_hi 16 (by norm_num) (157/256) 157 256 (3063769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (79/128) 158 256 (2919455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((17:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (1475975/8388608) :=
  rpow_hi 17 (by norm_num) (157/256) 157 256 (1475975/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (79/128) 158 256 (704565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((18:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (2850265/16777216) :=
  rpow_hi 18 (by norm_num) (157/256) 157 256 (2850265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-((79/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (79/128) 158 256 (2725767/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((19:ℕ)):ℝ)^(-((157/256):ℝ)) ≤ (344663/2097152) :=
  rpow_hi 19 (by norm_num) (157/256) 157 256 (344663/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((-9642824849/10000000000) ≤ Real.cos (6983/2048) ∧ Real.cos (6983/2048) ≤ (-602676553/625000000)) ∧ ((-1324379943/5000000000) ≤ Real.sin (6983/2048) ∧ Real.sin (6983/2048) ≤ (-529751977/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-9408404443/10000000000) ≤ Real.cos (2863/1024) ∧ Real.cos (2863/1024) ≤ (-4704202221/5000000000)) ∧ ((1694249527/5000000000) ≤ Real.sin (2863/1024) ∧ Real.sin (2863/1024) ≤ (677699811/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((8599398421/10000000000) ≤ Real.cos (1097/2048) ∧ Real.cos (1097/2048) ≤ (4299699211/5000000000)) ∧ ((1020790807/2000000000) ≤ Real.sin (1097/2048) ∧ Real.sin (1097/2048) ≤ (1275988509/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-8704614401/10000000000) ≤ Real.cos (117/32) ∧ Real.cos (117/32) ≤ (-340024/390625)) ∧ ((-4922366113/10000000000) ≤ Real.sin (117/32) ∧ Real.sin (117/32) ≤ (-153823941/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((9969891651/10000000000) ≤ Real.cos (12709/2048) ∧ Real.cos (12709/2048) ≤ (2492472913/2500000000)) ∧ ((-775409861/10000000000) ≤ Real.sin (12709/2048) ∧ Real.sin (12709/2048) ≤ (-38770493/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-867541801/1250000000) ≤ Real.cos (505/128) ∧ Real.cos (505/128) ≤ (-6940334407/10000000000)) ∧ ((-3599713819/5000000000) ≤ Real.sin (505/128) ∧ Real.sin (505/128) ≤ (-7199427637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((770672723/1000000000) ≤ Real.cos (11453/2048) ∧ Real.cos (11453/2048) ≤ (7706727231/10000000000)) ∧ ((-6372311621/10000000000) ≤ Real.sin (11453/2048) ∧ Real.sin (11453/2048) ≤ (-318615581/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((1418691763/2000000000) ≤ Real.cos (801/1024) ∧ Real.cos (801/1024) ≤ (55417647/78125000)) ∧ ((88107571/125000000) ≤ Real.sin (801/1024) ∧ Real.sin (801/1024) ≤ (7048605681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-1294843671/2500000000) ≤ Real.cos (1083/512) ∧ Real.cos (1083/512) ≤ (-5179374683/10000000000)) ∧ ((8554184817/10000000000) ≤ Real.sin (1083/512) ∧ Real.sin (1083/512) ≤ (4277092409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-9819213079/10000000000) ≤ Real.cos (853/256) ∧ Real.cos (853/256) ≤ (-4909606539/5000000000)) ∧ ((-473223951/2500000000) ≤ Real.sin (853/256) ∧ Real.sin (853/256) ≤ (-1892895803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-2582565597/10000000000) ≤ Real.cos (2279/512) ∧ Real.cos (2279/512) ≤ (-645641399/2500000000)) ∧ ((-2415190921/2500000000) ≤ Real.sin (2279/512) ∧ Real.sin (2279/512) ≤ (-9660763683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((3498279261/5000000000) ≤ Real.cos (5619/1024) ∧ Real.cos (5619/1024) ≤ (6996558523/10000000000)) ∧ ((-7144800127/10000000000) ≤ Real.sin (5619/1024) ∧ Real.sin (5619/1024) ≤ (-3572400063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((2464406633/2500000000) ≤ Real.cos (173/1024) ∧ Real.cos (173/1024) ≤ (9857626533/10000000000)) ∧ ((6568077/39062500) ≤ Real.sin (173/1024) ∧ Real.sin (173/1024) ≤ (1681427713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-106612009/312500000) ≤ Real.cos (1965/1024) ∧ Real.cos (1965/1024) ≤ (-3411584287/10000000000)) ∧ ((9400058119/10000000000) ≤ Real.sin (1965/1024) ∧ Real.sin (1965/1024) ≤ (235001453/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-9450604927/10000000000) ≤ Real.cos (1779/512) ∧ Real.cos (1779/512) ≤ (-4725302463/5000000000)) ∧ ((-1634477479/5000000000) ≤ Real.sin (1779/512) ∧ Real.sin (1779/512) ≤ (-3268954957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-310818231/625000000) ≤ Real.cos (8585/2048) ∧ Real.cos (8585/2048) ≤ (-994618339/2000000000)) ∧ ((-8675733917/10000000000) ≤ Real.sin (8585/2048) ∧ Real.sin (8585/2048) ≤ (-2168933479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp246 : (333989/2097152) ≤ (((20:ℕ)):ℝ)^(-((157/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (157/256) 157 256 (333989/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((20:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (337921/2097152) :=
  rpow_hi 20 (by norm_num) (39/64) 156 256 (337921/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 80 128 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((2:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (10937751/16777216) :=
  rpow_hi 2 (by norm_num) (79/128) 79 128 (10937751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 80 128 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((3:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4258109/8388608) :=
  rpow_hi 3 (by norm_num) (79/128) 79 128 (4258109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 80 128 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((4:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (7130765/16777216) :=
  rpow_hi 4 (by norm_num) (79/128) 79 128 (7130765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 80 128 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((5:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (6213331/16777216) :=
  rpow_hi 5 (by norm_num) (79/128) 79 128 (6213331/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 80 128 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((6:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5552069/16777216) :=
  rpow_hi 6 (by norm_num) (79/128) 79 128 (5552069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 80 128 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((7:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (5048195/16777216) :=
  rpow_hi 7 (by norm_num) (79/128) 79 128 (5048195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 80 128 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((8:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (4648837/16777216) :=
  rpow_hi 8 (by norm_num) (79/128) 79 128 (4648837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 80 128 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((9:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1080721/4194304) :=
  rpow_hi 9 (by norm_num) (79/128) 79 128 (1080721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 80 128 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((10:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1012681/4194304) :=
  rpow_hi 10 (by norm_num) (79/128) 79 128 (1012681/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 80 128 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((11:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (954829/4194304) :=
  rpow_hi 11 (by norm_num) (79/128) 79 128 (954829/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 80 128 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((12:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (904905/4194304) :=
  rpow_hi 12 (by norm_num) (79/128) 79 128 (904905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 80 128 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((13:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3445151/16777216) :=
  rpow_hi 13 (by norm_num) (79/128) 79 128 (3445151/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 80 128 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((14:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3291125/16777216) :=
  rpow_hi 14 (by norm_num) (79/128) 79 128 (3291125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 80 128 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((15:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (3153925/16777216) :=
  rpow_hi 15 (by norm_num) (79/128) 79 128 (3153925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 80 128 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((16:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1515383/8388608) :=
  rpow_hi 16 (by norm_num) (79/128) 79 128 (1515383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 80 128 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((17:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (729865/4194304) :=
  rpow_hi 17 (by norm_num) (79/128) 79 128 (729865/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 80 128 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((18:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2818265/16777216) :=
  rpow_hi 18 (by norm_num) (79/128) 79 128 (2818265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 80 128 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((19:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (681443/4194304) :=
  rpow_hi 19 (by norm_num) (79/128) 79 128 (681443/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((-1286441923/2500000000) ≤ Real.cos (267/64) ∧ Real.cos (267/64) ≤ (-5145767691/10000000000)) ∧ ((-8574443123/10000000000) ≤ Real.sin (267/64) ∧ Real.sin (267/64) ≤ (-4287221561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 20 (by norm_num) (5/8) 80 128 (2579739/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((20:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2640833/16777216) :=
  rpow_hi 20 (by norm_num) (79/128) 79 128 (2640833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((705710287/5000000000) ≤ Real.cos (9941/2048) ∧ Real.cos (9941/2048) ≤ (56456823/400000000)) ∧ ((-9899893533/10000000000) ≤ Real.sin (9941/2048) ∧ Real.sin (9941/2048) ≤ (-2474973383/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 21 (by norm_num) (5/8) 80 128 (625565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((21:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2562495/16777216) :=
  rpow_hi 21 (by norm_num) (79/128) 79 128 (2562495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((1779408601/2500000000) ≤ Real.cos (11273/2048) ∧ Real.cos (11273/2048) ≤ (1423526881/2000000000)) ∧ ((-1404838503/2000000000) ≤ Real.sin (11273/2048) ∧ Real.sin (11273/2048) ≤ (-3512096257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (1215277/8388608) ≤ (((22:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 22 (by norm_num) (5/8) 80 128 (1215277/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((22:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (155623/1048576) :=
  rpow_hi 22 (by norm_num) (79/128) 79 128 (155623/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((9875915707/10000000000) ≤ Real.cos (12545/2048) ∧ Real.cos (12545/2048) ≤ (2468978927/2500000000)) ∧ ((-785221137/5000000000) ≤ Real.sin (12545/2048) ∧ Real.sin (12545/2048) ≤ (-1570442273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (2363957/16777216) ≤ (((23:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 23 (by norm_num) (5/8) 80 128 (2363957/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((23:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2422585/16777216) :=
  rpow_hi 23 (by norm_num) (79/128) 79 128 (2422585/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((1609315737/10000000000) ≤ Real.cos (4991/1024) ∧ Real.cos (4991/1024) ≤ (804657869/5000000000)) ∧ ((-9869655661/10000000000) ≤ Real.sin (4991/1024) ∧ Real.sin (4991/1024) ≤ (-493482783/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((99060431/100000000) ≤ Real.cos (12587/2048) ∧ Real.cos (12587/2048) ≤ (9906043101/10000000000)) ∧ ((-1367592813/10000000000) ≤ Real.sin (12587/2048) ∧ Real.sin (12587/2048) ≤ (-341898203/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (2301905/16777216) ≤ (((24:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 24 (by norm_num) (5/8) 80 128 (2301905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((24:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (1179889/8388608) :=
  rpow_hi 24 (by norm_num) (79/128) 79 128 (1179889/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((5158398707/10000000000) ≤ Real.cos (2107/2048) ∧ Real.cos (2107/2048) ≤ (1289599677/2500000000)) ∧ ((535428139/625000000) ≤ Real.sin (2107/2048) ∧ Real.sin (2107/2048) ≤ (342674009/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (1121959/8388608) ≤ (((25:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 25 (by norm_num) (5/8) 80 128 (1121959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((25:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2301067/16777216) :=
  rpow_hi 25 (by norm_num) (79/128) 79 128 (2301067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((-1588017/250000000) ≤ Real.cos (1615/1024) ∧ Real.cos (1615/1024) ≤ (-63520679/10000000000)) ∧ ((4999899127/5000000000) ≤ Real.sin (1615/1024) ∧ Real.sin (1615/1024) ≤ (1999959651/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (2189581/16777216) ≤ (((26:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 26 (by norm_num) (5/8) 80 128 (2189581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((26:ℕ)):ℝ)^(-((79/128):ℝ)) ≤ (2246035/16777216) :=
  rpow_hi 26 (by norm_num) (79/128) 79 128 (2246035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (155/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-101/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-254056057/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6325975421/10000000000) := imul_px (-254056057/400000000) (-6325975421/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1788318867/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-70160709/400000000) := imul_px (-1788318867/10000000000) (-70160709/400000000) hp2 hs2 (by norm_num)
  have hS2 : (145943943/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3674024579/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1788318867/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-70160709/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2438774063/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4843856339/10000000000) := imul_px (-2438774063/5000000000) (-4843856339/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (844338659/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1732391863/10000000000) := imul_nn (844338659/5000000000) (1732391863/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1228949551/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-14622897/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-99641549/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10812931/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3683798913/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3724718183/10000000000) := imul_nn (3683798913/10000000000) (3724718183/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (555515931/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2268592607/10000000000) := imul_nn (555515931/2500000000) (2268592607/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1227424681/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2554886423/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (84896887/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (449393349/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3296853937/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3255463957/10000000000) := imul_px (-3296853937/10000000000) (-3255463957/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-192115373/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-468344667/2500000000) := imul_px (-192115373/1000000000) (-468344667/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-33680183/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-350288767/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40253689/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (373588077/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1685390091/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3397201777/10000000000) := imul_nn (1685390091/5000000000) (3397201777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-244437343/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-202361623/10000000000) := imul_px (-244437343/10000000000) (-202361623/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2528775607/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2696624243/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-21584449/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (85613227/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1558745829/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-756153207/5000000000) := imul_px (-1558745829/10000000000) (-756153207/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2661460023/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (675447691/2500000000) := imul_nn (2661460023/10000000000) (675447691/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (485014889/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1184317829/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (20946329/80000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1436508609/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-61649953/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-481988881/2500000000) := imul_px (-61649953/312500000) (-481988881/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1050693859/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2057289611/10000000000) := imul_px (-1050693859/5000000000) (-2057289611/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-501384359/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-148727539/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (516903407/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (815727607/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (16389977/80000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1045724857/5000000000) := imul_nn (16389977/80000000) (1045724857/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-842771787/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-820128109/5000000000) := imul_px (-842771787/5000000000) (-820128109/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1045978407/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1347812019/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1168640167/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-824528611/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (107441363/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (440584081/2500000000) := imul_nn (107441363/625000000) (440584081/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (880678163/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (451089879/2500000000) := imul_nn (880678163/5000000000) (451089879/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (553008043/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3110148343/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (592716159/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (195966181/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-254289763/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1228018207/10000000000) := imul_px (-254289763/2000000000) (-1228018207/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1973704539/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1006152523/5000000000) := imul_nn (1973704539/10000000000) (1006152523/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (7467957/50000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (235266267/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1283210349/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2992135951/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-274874501/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2170161551/10000000000) := imul_px (-274874501/1250000000) (-2170161551/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-1867547/39062500) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-218794929/5000000000) := imul_px (-1867547/39062500) (-218794929/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-11021947/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-57606283/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1044164333/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2554546093/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-107135057/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-123657013/2500000000) := imul_px (-107135057/2000000000) (-123657013/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-415661519/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2048600051/10000000000) := imul_px (-415661519/2000000000) (-2048600051/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1241079893/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-782659467/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (10021071/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (252973021/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (714113209/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (146835361/1000000000) := imul_nn (714113209/5000000000) (146835361/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-144802081/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-703872747/5000000000) := imul_px (-144802081/1000000000) (-703872747/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (7485861/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (685694143/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1437999739/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-225449863/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (15226329/80000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (120641951/625000000) := imul_nn (15226329/80000000) (120641951/625000000) hp15 hc15 (by norm_num)
  have hi15 : (343365909/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (76441993/2000000000) := imul_nn (343365909/10000000000) (76441993/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (41808753/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2615965359/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-109463383/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-519589487/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (52996441/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (111028111/1250000000) := imul_nn (52996441/625000000) (111028111/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1646354431/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (210067261/1250000000) := imul_nn (1646354431/10000000000) (210067261/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1469190353/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3504190247/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (551720601/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1160948601/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-669053919/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-629860551/10000000000) := imul_px (-669053919/10000000000) (-629860551/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (83638517/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1703832609/10000000000) := imul_nn (83638517/500000000) (1703832609/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2269326787/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (89822803/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2224490941/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (286478121/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2948461/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-81123859/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1590862767/10000000000) := imul_px (-81123859/500000000) (-1590862767/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (667944711/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (70704933/1000000000) := imul_nn (667944711/10000000000) (70704933/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (646849607/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1283466929/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (723108913/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (178591527/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1427053/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-801191511/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-786222957/5000000000) := imul_px (-801191511/5000000000) (-786222957/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-603253869/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-564981739/10000000000) := imul_px (-603253869/10000000000) (-564981739/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-191106683/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-57795797/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2289181783/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3006848801/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (345923/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-161326747/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-76868009/1000000000) := imul_px (-161326747/2000000000) (-76868009/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1454703311/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1422084707/10000000000) := imul_px (-1454703311/10000000000) (-1422084707/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-35243343/200000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-42306363/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (104309809/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (792382047/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2687341/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (270214777/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (305281489/10000000000) := imul_nn (270214777/10000000000) (305281489/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-394586739/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-31076599/200000000) := imul_px (-394586739/2500000000) (-31076599/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-1491952373/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-376188793/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-185967121/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (241673/78125000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2581811/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2613179/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (17708582215284389917/409600000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2912481/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2839/512) (5345/524288) (by norm_num) hx22
  have hc22r : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (233281101/312500000) := cos_encl2 _ (2839/512) (isub (1831847057/2500000000) (233281101/312500000) (imul_nn (3697999773/5000000000) (3698191957/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34305659/5000000000) (34305659/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654290713/10000000000) := sin_encl2 _ (2839/512) (iadd (-1361089889/2000000000) (-6654290713/10000000000) (imul_py (-6730044949/10000000000) (-6729695209/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-4712781/625000000) (4712781/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (233281101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6654290713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (281899147/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1162729787/10000000000) := imul_nn (281899147/2500000000) (1162729787/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-530000257/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1024015007/10000000000) := imul_px (-530000257/5000000000) (-1024015007/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-72871157/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (410352201/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-901934499/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-993080863/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2513251/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2544227/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (8981623181526346087/204800000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3227761/524288) (3238799/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6315/1024) (5519/524288) (by norm_num) hx23
  have hc23r : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (310774233/312500000) := cos_encl2 _ (6315/1024) (isub (4959908821/5000000000) (310774233/312500000) (imul_nn (993202139/1000000000) (2483142927/2500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-3050937/2500000000) (3050937/2500000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1054697443/10000000000) := sin_encl2 _ (6315/1024) (iadd (-1263875231/10000000000) (-1054697443/10000000000) (imul_py (-579659227/5000000000) (-57962711/500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-104556777/10000000000) (104556777/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4959908821/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (310774233/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1263875231/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1054697443/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (743001449/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (377025697/2500000000) := imul_nn (743001449/5000000000) (377025697/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-191663831/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-39498797/2500000000) := imul_px (-191663831/10000000000) (-39498797/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (1121647113/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1918454989/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1995532829/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1151076051/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-76438441/1000000000) (-442524837/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-27924305459/10000000000) (-8049944697/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (17089033327/5000000000) (8671591031/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1097875357/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (18143949893/10000000000) := iadd (1097875357/2000000000) (18143949893/10000000000) (iadd (-28688689869/10000000000) (-16542414231/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7844136121/5000000000) (26845723781/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (454135473/10000000000) (99386889/1250000000) hM hI23 (by norm_num)
  have f3 := icmul (-4408268113/10000000000) (-908472331/2500000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (9263533227/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (30799856421/10000000000) := isub (9263533227/5000000000) (30799856421/10000000000) (isub (1489317713/1000000000) (6597897077/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (155/256) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (27/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-120176941/2000000000) (-29313729/500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-107281209/400000000) (-2209849687/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-328291493/1000000000) (-2796124267/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (20784449713/10000000000) (844139917/400000000) hT hr23 (by norm_num)
  have v2 := imul_nx (62334039/10000000000) (38183029/5000000000) hM hi23 (by norm_num)
  have hYI := isub (4141616731/2000000000) (10520581943/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2412414551/10000000000) (-47467041/200000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245070893243/1250000000) (-1958683683871/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1136428833/400000000) (29517345429/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-147836838943/5000000000) (-291060963049/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-565740751/10000000000) (-448875717/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-296239418637/10000000000) (-145754919383/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1055460337/2500000000) (2225759547/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (15473129843/5000000000) (37576981013/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-6671027933/2000000000) (-1655921287/625000000) g3 g4 (by norm_num)
  have hPR2 : (5814107691/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (18729212291/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1577126511/2000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (10174909579/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5814107691/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1577126511/2000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (77/128) (155/256) (57317/4096) (2544227/16777216) (5814107691/10000000000) (1577126511/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (155/256) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-101/256) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5513479/8388608) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (1985520098711295603/204800000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447793/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (437/128) (305/131072) (by norm_num) hx2
  have hc2r : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9624803521/10000000000) := cos_encl2 _ (437/128) (isub (-4818676919/5000000000) (-9624803521/10000000000) (imul_py (-4815545859/5000000000) (-9631065641/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-156553/250000000) (156553/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-533738273/2000000000) := sin_encl2 _ (437/128) (iadd (-1356760543/5000000000) (-533738273/2000000000) (imul_py (-2691109869/10000000000) (-1345551291/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-22411217/10000000000) (22411217/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818676919/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9624803521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356760543/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-533738273/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3167113543/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6308870489/10000000000) := imul_px (-3167113543/5000000000) (-6308870489/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1783483211/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1749275001/10000000000) := imul_px (-1783483211/10000000000) (-1749275001/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1832886457/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3691129511/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1783483211/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1749275001/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8626567/16777216) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (3146974900887131381/204800000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1467735/524288) (1471657/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5741/2048) (1961/524288) (by norm_num) hx3
  have hc3r : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9420488033/10000000000) := cos_encl2 _ (5741/2048) (isub (-4722692969/5000000000) (-9420488033/10000000000) (imul_py (-4716484989/5000000000) (-9432903993/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310399/250000000) (310399/250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3354781811/10000000000) := sin_encl2 _ (5741/2048) (iadd (51315533/156250000) (3354781811/10000000000) (imul_nn (3319476351/10000000000) (829874893/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-35282239/10000000000) (35282239/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4722692969/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9420488033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (51315533/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3354781811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4856661239/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4823113789/10000000000) := imul_px (-4856661239/10000000000) (-4823113789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (840722999/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (68998933/400000000) := imul_nn (840722999/5000000000) (68998933/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-47635533/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-565992139/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-102037213/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-6075419/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7247555/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (3971040197425255191/204800000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (566531/1048576) (576253/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (279/512) (4861/1048576) (by norm_num) hx4
  have hc4r : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8575707681/10000000000) := cos_encl2 _ (279/512) (isub (8527556219/10000000000) (8575707681/10000000000) (imul_nn (2137896501/2500000000) (1068959737/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-4805957/2000000000) (4805957/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (326447299/625000000) := sin_encl2 _ (279/512) (iadd (128595329/250000000) (326447299/625000000) (imul_nn (2591728561/5000000000) (2591756411/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19821981/5000000000) (19821981/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8527556219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8575707681/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (128595329/250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (326447299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3663904249/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3704602307/10000000000) := imul_nn (3663904249/10000000000) (3704602307/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2210063283/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2256340747/10000000000) := imul_nn (2210063283/10000000000) (2256340747/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (618253981/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2572618029/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (210802607/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2232039071/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6331631/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (9220469800329613743/409600000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (959719/262144) (962585/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7509/2048) (1433/262144) (by norm_num) hx5
  have hc5r : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4313080241/5000000000) := cos_encl2 _ (7509/2048) (isub (-8681078613/10000000000) (-4313080241/5000000000) (imul_py (-2163421049/2500000000) (-8653554899/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-27394417/10000000000) (27394417/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-496398217/1000000000) := sin_encl2 _ (7509/2048) (iadd (-1011733421/2000000000) (-496398217/1000000000) (imul_py (-1252840519/2500000000) (-5011287199/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-47305029/10000000000) (47305029/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8681078613/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4313080241/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1011733421/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-496398217/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-655238467/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-323506109/1000000000) := imul_px (-655238467/2000000000) (-323506109/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1909113733/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1861637701/10000000000) := imul_px (-1909113733/10000000000) (-1861637701/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-803176411/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-662443061/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (198912337/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (37040137/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5669879/16777216) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (10264989999202176209/409600000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1628255/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12733/2048) (1569/262144) (by norm_num) hx6
  have hc6r : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (199644703/200000000) := cos_encl2 _ (12733/2048) (isub (9974173537/10000000000) (199644703/200000000) (imul_nn (9978114979/10000000000) (2494573427/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1970721/5000000000) (1970721/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119758029/2000000000) := sin_encl2 _ (12733/2048) (iadd (-179561827/2500000000) (-119758029/2000000000) (imul_py (-5268197/80000000) (-164628207/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59722683/10000000000) (59722683/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974173537/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (199644703/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-179561827/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-119758029/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (523011/1562500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3373507587/10000000000) := imul_nn (523011/1562500) (3373507587/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-48546497/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-50237559/2500000000) := imul_px (-48546497/2000000000) (-50237559/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2544093989/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1355532263/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-10955037/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (84725567/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5164635/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (11148119243932537291/409600000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185593/1048576) (2199175/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2141/1024) (6791/1048576) (by norm_num) hx7
  have hc7r : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912702629/10000000000) := cos_encl2 _ (2141/1024) (isub (-251260611/500000000) (-4912702629/10000000000) (imul_py (-496900953/1000000000) (-4968905319/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5620269/1000000000) (5620269/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (54439087/62500000) := sin_encl2 _ (2141/1024) (iadd (8645709313/10000000000) (54439087/62500000) (imul_nn (4338945309/5000000000) (1735614523/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-6436261/2000000000) (6436261/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-251260611/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4912702629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8645709313/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (54439087/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-193367801/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-750427407/5000000000) := imul_px (-193367801/1250000000) (-750427407/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (528261343/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2681331769/10000000000) := imul_nn (528261343/2000000000) (2681331769/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (997151581/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (75638107/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2597486567/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2850782903/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4763513/16777216) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (11913120592278423829/409600000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1039649/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (2027/512) (1825/262144) (by norm_num) hx8
  have hc8r : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1358063271/2000000000) := cos_encl2 _ (2027/512) (isub (-1723009047/2500000000) (-1358063271/2000000000) (imul_py (-3420629583/5000000000) (-6841093377/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25388511/5000000000) (25388511/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7245834833/10000000000) := sin_encl2 _ (2027/512) (iadd (-7341266851/10000000000) (-7245834833/10000000000) (imul_py (-3646819609/5000000000) (-3646731233/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-47627633/10000000000) (47627633/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1723009047/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1358063271/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341266851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7245834833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1956838607/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-47808967/250000000) := imul_px (-1956838607/10000000000) (-47808967/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1042193773/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-81625859/400000000) := imul_px (-1042193773/5000000000) (-81625859/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-479843513/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-87768621/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (513099021/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (202534107/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2217819/8388608) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (3146974900888460509/102400000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5870941/1048576) (5886627/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5741/1024) (7843/1048576) (by norm_num) hx9
  have hc9r : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7843026297/10000000000) := cos_encl2 _ (5741/1024) (isub (7749124659/10000000000) (7843026297/10000000000) (imul_nn (7795966437/10000000000) (7796184519/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-23420889/5000000000) (23420889/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6204059909/10000000000) := sin_encl2 _ (5741/1024) (iadd (-6320860831/10000000000) (-6204059909/10000000000) (imul_py (-6262547961/10000000000) (-6262372779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5831287/1000000000) (5831287/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7749124659/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7843026297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6320860831/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6204059909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (406247699/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (414715117/2000000000) := imul_nn (406247699/2000000000) (414715117/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-417784609/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-813119279/5000000000) := imul_px (-417784609/2500000000) (-813119279/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1071551469/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1371426617/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-231607883/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-81610213/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2080757/8388608) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (1319150999775752719/40960000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (413995/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1633/2048) (4053/524288) (by norm_num) hx10
  have hc10r : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7041270411/10000000000) := cos_encl2 _ (1633/2048) (isub (3465217939/5000000000) (7041270411/10000000000) (imul_nn (6985748773/10000000000) (1746489379/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11062579/2000000000) (11062579/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7209170631/10000000000) := sin_encl2 _ (1633/2048) (iadd (3550473583/5000000000) (7209170631/10000000000) (imul_nn (7154951999/10000000000) (3577582899/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-54004833/10000000000) (54004833/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465217939/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7041270411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3550473583/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7209170631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1703669391/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1746555889/10000000000) := imul_nn (1703669391/10000000000) (1746555889/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (349117041/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1788202793/10000000000) := imul_nn (349117041/2000000000) (1788202793/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (138761043/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1558991253/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (58754579/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (972100663/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1964081/8388608) := rpow_mid 11 (by norm_num) rp84 rp85 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (6868771008928249693/204800000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226033/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1091/512) (8335/1048576) (by norm_num) hx11
  have hc11r : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1311220931/2500000000) := cos_encl2 _ (1091/512) (isub (-268987037/500000000) (-1311220931/2500000000) (imul_py (-1328099037/2500000000) (-1328057079/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-4209037/625000000) (4209037/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4257221883/5000000000) := sin_encl2 _ (1091/512) (iadd (2107430239/2500000000) (4257221883/5000000000) (imul_nn (2117987133/2500000000) (847221619/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5278447/1250000000) (5278447/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-268987037/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1311220931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2107430239/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4257221883/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-314898687/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-608284729/5000000000) := imul_px (-314898687/2500000000) (-608284729/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (488825949/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (498385943/2500000000) := imul_nn (488825949/2500000000) (498385943/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (11840829/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (237676631/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1271424793/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (593128887/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3726573/16777216) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (14236030196630083927/409600000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1751067/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6857/2048) (4325/524288) (by norm_num) hx12
  have hc12r : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9770187773/10000000000) := cos_encl2 _ (6857/2048) (isub (-9804357093/10000000000) (-9770187773/10000000000) (imul_py (-305857467/312500000) (-4893552961/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-16918149/10000000000) (16918149/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-394010767/2000000000) := sin_encl2 _ (6857/2048) (iadd (-532900581/2500000000) (-394010767/2000000000) (imul_py (-2050862971/10000000000) (-512698297/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-80739353/10000000000) (80739353/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9804357093/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9770187773/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-532900581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-394010767/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-217775419/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1719359/8000000) := imul_px (-217775419/1000000000) (-1719359/8000000) hp12 hc12 (by norm_num)
  have hi12 : (-59184221/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-216681467/5000000000) := imul_px (-59184221/1250000000) (-216681467/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-331064039/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-123892851/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1034687909/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2532281501/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1775139/8388608) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (14694594868891771671/409600000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4675687/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4575/1024) (9113/1048576) (by norm_num) hx13
  have hc13r : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29217759/125000000) := cos_encl2 _ (4575/1024) (isub (-2506154431/10000000000) (-29217759/125000000) (imul_py (-2421833307/10000000000) (-605435461/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21080281/2500000000) (21080281/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4840445447/5000000000) := sin_encl2 _ (4575/1024) (iadd (-972335281/1000000000) (-4840445447/5000000000) (imul_py (-4851152529/5000000000) (-4850969323/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-2630969/1250000000) (2630969/1250000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2506154431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-29217759/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-972335281/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4840445447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-265167503/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-12242423/250000000) := imul_px (-265167503/5000000000) (-12242423/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2057588433/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-202817679/1000000000) := imul_px (-2057588433/10000000000) (-202817679/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-298115771/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-368741311/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2357477/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (504104711/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1697249/8388608) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (188989493017005491/5120000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5781519/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5637/1024) (9231/1048576) (by norm_num) hx14
  have hc14r : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1436573857/2000000000) := cos_encl2 _ (5637/1024) (isub (7058981451/10000000000) (1436573857/2000000000) (imul_nn (3560393699/5000000000) (3560531669/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-61805947/10000000000) (61805947/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2717873/3906250) := sin_encl2 _ (5637/1024) (iadd (-708340561/1000000000) (-2717873/3906250) (imul_py (-7020716271/10000000000) (-7020444219/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-62689339/10000000000) (62689339/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058981451/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1436573857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708340561/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2717873/3906250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (706789247/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (726647241/5000000000) := imul_nn (706789247/5000000000) (726647241/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-143317021/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1393307623/10000000000) := imul_px (-143317021/1000000000) (-1393307623/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (22111541/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (35790593/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-56855313/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-27787591/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (813905/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (15514419602109181559/409600000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (186525/1048576) (205667/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (383/2048) (9571/1048576) (by norm_num) hx15
  have hc15r : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842612523/10000000000) := cos_encl2 _ (383/2048) (isub (4904131219/5000000000) (9842612523/10000000000) (imul_nn (2456308207/2500000000) (9825642133/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-1697039/1000000000) (1697039/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948920211/10000000000) := sin_encl2 _ (383/2048) (iadd (442368341/2500000000) (1948920211/10000000000) (imul_nn (929579031/5000000000) (1859235513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44842349/5000000000) (44842349/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4904131219/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9842612523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (442368341/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1948920211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (941631933/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (381991937/2000000000) := imul_nn (941631933/5000000000) (381991937/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (339752863/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (378188111/10000000000) := imul_nn (339752863/10000000000) (378188111/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (526094819/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (525154309/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-540814981/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-511014801/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3130857/16777216) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (7942080394853162909/204800000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1133063/1048576) (1152505/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (279/256) (9721/1048576) (by norm_num) hx16
  have hc16r : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (941685701/2000000000) := cos_encl2 _ (279/256) (isub (2271925313/5000000000) (941685701/2000000000) (imul_nn (1156510041/2500000000) (4626238967/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41094769/5000000000) (41094769/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8908434729/10000000000) := sin_encl2 _ (279/256) (iadd (88222771/100000000) (8908434729/10000000000) (imul_nn (4432582713/5000000000) (8865546403/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-21444163/5000000000) (21444163/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2271925313/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (941685701/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (88222771/100000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8908434729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (838808889/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (175731377/2000000000) := imul_nn (838808889/10000000000) (175731377/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (814309829/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (103902203/625000000) := imul_nn (814309829/5000000000) (103902203/625000000) hp16 hs16 (by norm_num)
  have hS16 : (588637633/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (350442843/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4273357/78125000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1151420447/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1509009/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (4057869812023169051/102400000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1011099/524288) (1021029/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3969/2048) (4965/524288) (by norm_num) hx17
  have hc17r : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3501411863/10000000000) := cos_encl2 _ (3969/2048) (isub (-3678347003/10000000000) (-3501411863/10000000000) (imul_py (-3589959921/10000000000) (-717959789/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-44193541/5000000000) (44193541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367387883/10000000000) := sin_encl2 _ (3969/2048) (iadd (9298975627/10000000000) (9367387883/10000000000) (imul_nn (4666486249/5000000000) (2333347753/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-33996871/10000000000) (33996871/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3678347003/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3501411863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9298975627/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9367387883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-132338017/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-622928149/10000000000) := imul_px (-132338017/2000000000) (-622928149/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (330871883/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1685079649/10000000000) := imul_nn (330871883/2000000000) (1685079649/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (14259363/62500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2881500281/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2201349111/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (22160157/78125000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2915359/16777216) := rpow_mid 18 (by norm_num) rp98 rp99 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (2069867475122717287/51200000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860055/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2803/1024) (10217/1048576) (by norm_num) hx18
  have hc18r : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577531283/5000000000) := cos_encl2 _ (2803/1024) (isub (-4616077691/5000000000) (-4577531283/5000000000) (imul_py (-9193827189/10000000000) (-9193390759/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-38328193/10000000000) (38328193/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005806023/2500000000) := sin_encl2 _ (2803/1024) (iadd (3843873747/10000000000) (1005806023/2500000000) (imul_nn (1966727777/5000000000) (786728457/2000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-89581807/10000000000) (89581807/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4616077691/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4577531283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3843873747/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1005806023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1604261833/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-62920079/400000000) := imul_px (-1604261833/10000000000) (-62920079/400000000) hp18 hc18 (by norm_num)
  have hi18 : (330222811/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (699111377/10000000000) := imul_nn (330222811/5000000000) (699111377/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (677236247/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (654249153/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2861794733/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3535611473/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2821467/16777216) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (16868690911639143771/409600000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (918571/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1789/512) (2603/262144) (by norm_num) hx19
  have hc19r : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1870042181/2000000000) := cos_encl2 _ (1789/512) (isub (-117740573/125000000) (-1870042181/2000000000) (imul_py (-2346239927/2500000000) (-9384497037/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-8571533/2500000000) (8571533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-335954221/1000000000) := sin_encl2 _ (1789/512) (iadd (-1773045649/5000000000) (-335954221/1000000000) (imul_py (-3452901867/10000000000) (-3452731641/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-93189431/10000000000) (93189431/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-117740573/125000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1870042181/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1773045649/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-335954221/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-792029241/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-388615889/2500000000) := imul_px (-792029241/5000000000) (-388615889/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-23854207/400000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-34907541/625000000) := imul_px (-23854207/400000000) (-34907541/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-181364447/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-983861/40000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1132719779/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2977090817/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2735189/16777216) := rpow_mid 20 (by norm_num) rp102 rp103 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (17162550195185417721/409600000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1101385/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8625/2048) (2615/262144) (by norm_num) hx20
  have hc20r : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294685657/625000000) := cos_encl2 _ (8625/2048) (isub (-1222550647/2500000000) (-294685657/625000000) (imul_py (-4802706029/10000000000) (-4802467071/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-87496559/10000000000) (87496559/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8722858243/10000000000) := sin_encl2 _ (8625/2048) (iadd (-8819112801/10000000000) (-8722858243/10000000000) (imul_py (-8771203727/10000000000) (-8770767317/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-23954537/5000000000) (23954537/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1222550647/2500000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-294685657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8819112801/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8722858243/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-99656197/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-379868651/5000000000) := imul_px (-99656197/1250000000) (-379868651/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-287555937/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1405540241/10000000000) := imul_px (-287555937/2000000000) (-1405540241/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1704071811/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-125712819/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (827659873/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (98221911/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2624171/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2655571/16777216) := rpow_mid 21 (by norm_num) rp104 rp105 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (17442069045712093649/409600000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5121187/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10023/2048) (10589/1048576) (by norm_num) hx21
  have hc21r : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238236117/1250000000) := cos_encl2 _ (10023/2048) (isub (68286033/400000000) (238236117/1250000000) (imul_nn (903236911/5000000000) (1806565939/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-99322997/10000000000) (99322997/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2454179327/2500000000) := sin_encl2 _ (10023/2048) (iadd (-4926852937/5000000000) (-2454179327/2500000000) (imul_py (-1229432793/1250000000) (-4917480419/5000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1824353/1000000000) (1824353/1000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (68286033/400000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (238236117/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4926852937/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2454179327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (133510103/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (301672423/10000000000) := imul_nn (133510103/5000000000) (301672423/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1559687589/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1535460047/10000000000) := imul_px (-1559687589/10000000000) (-1535460047/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-287410321/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-704030129/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-183006929/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (36090529/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2550825/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (322727/2097152) := rpow_mid 22 (by norm_num) rp106 rp107 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (17708582215284389917/409600000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2912481/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2839/512) (5345/524288) (by norm_num) hx22
  have hc22r : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (233281101/312500000) := cos_encl2 _ (2839/512) (isub (1831847057/2500000000) (233281101/312500000) (imul_nn (3697999773/5000000000) (3698191957/5000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34305659/5000000000) (34305659/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6654290713/10000000000) := sin_encl2 _ (2839/512) (iadd (-1361089889/2000000000) (-6654290713/10000000000) (imul_py (-6730044949/10000000000) (-6729695209/10000000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-4712781/625000000) (4712781/625000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1831847057/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (233281101/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1361089889/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6654290713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (222812713/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1148774871/10000000000) := imul_nn (222812713/2000000000) (1148774871/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-52363927/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-505862567/5000000000) := imul_px (-52363927/500000000) (-505862567/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-8074701/250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (222372371/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-111206641/625000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-195126921/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (-175465699/10000000000) (31857219/2500000000) hM hS22 (by norm_num)
  have e2 := imul_px (-24898558759/10000000000) (-13646022099/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (2450939843/1000000000) (12636523581/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (-141156507/2500000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (11754453939/10000000000) := iadd (-141156507/2500000000) (11754453939/10000000000) (iadd (-12537012229/5000000000) (-13518593223/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4519703489/10000000000) (6223494721/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (381107267/10000000000) (350995961/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-576003197/250000000) (-5564488237/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (17036257537/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (14441257667/5000000000) := isub (17036257537/10000000000) (14441257667/5000000000) (isub (-5221695411/10000000000) (2921193727/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (155/256) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (27/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-226613793/5000000000) (-10879527/250000000) hM hr22 (by norm_num)
  have u2 := imul_px (-14654996113/10000000000) (-7075406851/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-15108223699/10000000000) (-7292997391/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3895550637/2500000000) (2009409463/1250000000) hT hr22 (by norm_num)
  have v2 := imul_nx (39520513/1000000000) (25824007/625000000) hM hi22 (by norm_num)
  have hYI := isub (3792254609/2500000000) (7840035287/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-480834961/2000000000) (-147819519/625000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-980279453099/5000000000) (-15669403553/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (3687930107/1250000000) (6122116089/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-28153010057/1250000000) (-43641778959/2000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-8014451/25000000) (-596987453/2000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-28553732607/1250000000) (-11059691603/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3286870849/10000000000) (3516466561/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (12385257351/625000000) (205325126887/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-101019128019/5000000000) (-38929530211/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2931553369/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (3694142073/2000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (337237033/400000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (2570088051/1250000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2931553369/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (337237033/400000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (155/256) (39/64) (57317/4096) (322727/2097152) (2931553369/5000000000) (337237033/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (155/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-101/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11026953/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt108.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt108.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt108.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt108.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6343779473/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1579476877/2500000000) := imul_px (-6343779473/10000000000) (-1579476877/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-14193509/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1781245291/10000000000) := imul_px (-14193509/78125000) (-1781245291/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3656220527/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (920523123/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-14193509/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1781245291/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4313281/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt109.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt109.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt109.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt109.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2444849729/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-151765639/312500000) := imul_px (-2444849729/5000000000) (-151765639/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1653465327/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1696310217/10000000000) := imul_nn (1653465327/10000000000) (1696310217/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1233478931/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-293601989/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6532153/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-42467537/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3623775/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt110.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt110.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt110.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt110.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3662389127/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1852074711/5000000000) := imul_nn (3662389127/10000000000) (1852074711/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1127911569/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (575842639/2500000000) := imul_nn (1127911569/5000000000) (575842639/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (607227549/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1264870733/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2092519313/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1109217741/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3165813/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt111.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt111.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt111.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt111.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-655230777/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3235028303/10000000000) := imul_px (-655230777/2000000000) (-3235028303/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-977899041/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1908897513/10000000000) := imul_px (-977899041/5000000000) (-1908897513/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-847243689/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-705286837/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (136721231/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (309537969/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2834937/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt112.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt112.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt112.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt112.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (84334363/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3399373461/10000000000) := imul_nn (84334363/250000000) (3399373461/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-204953069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-81253517/5000000000) := imul_px (-204953069/10000000000) (-81253517/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2526130831/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (84190207/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-34115919/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (29406187/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2582315/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt113.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt113.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt113.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt113.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-199088019/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1546185153/10000000000) := imul_px (-199088019/1250000000) (-1546185153/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (165099061/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2682249973/10000000000) := imul_nn (165099061/625000000) (2682249973/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (933426679/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1147901471/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1286676569/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (707320227/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1190877/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt114.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt114.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt114.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt114.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1944183267/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-189935393/1000000000) := imul_px (-1944183267/10000000000) (-189935393/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2127696837/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-65122423/312500000) := imul_px (-2127696837/10000000000) (-65122423/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-252689147/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-751452459/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (445656301/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (186340843/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4435633/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt115.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt115.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt115.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt115.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (518319003/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2115189007/10000000000) := imul_nn (518319003/2500000000) (2115189007/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-16547463/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-805026789/5000000000) := imul_px (-16547463/100000000) (-805026789/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (8300933/78125000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (340934137/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1209089999/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-432345103/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4161509/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1691724831/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (433826773/2500000000) := imul_nn (1691724831/10000000000) (433826773/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (893759663/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1830479273/10000000000) := imul_nn (893759663/5000000000) (1830479273/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (550848851/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (77476091/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (578429327/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (965789067/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3928157/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt117.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt117.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt117.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt117.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1302781953/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-629328707/5000000000) := imul_px (-1302781953/10000000000) (-629328707/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1953550057/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (498231083/2500000000) := imul_nn (1953550057/10000000000) (498231083/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (725731151/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (920193113/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (316497423/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2958713399/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (465821/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt118.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt118.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt118.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt118.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2191414317/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2161944407/10000000000) := imul_px (-2191414317/10000000000) (-2161944407/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-51465557/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-473432381/10000000000) := imul_px (-51465557/1000000000) (-473432381/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-147990403/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-321558181/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1008661907/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1242640509/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3550273/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt119.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt119.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt119.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt119.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-49985331/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-114943321/2500000000) := imul_px (-49985331/1000000000) (-114943321/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2086453989/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-257181763/1250000000) := imul_px (-2086453989/10000000000) (-257181763/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-49592213/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-156266293/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-2765207/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (213913457/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3394493/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt120.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt120.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt120.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt120.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (726178943/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (373149263/2500000000) := imul_nn (726178943/5000000000) (373149263/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-711653279/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-276509553/2000000000) := imul_px (-711653279/5000000000) (-276509553/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (212552561/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (711265587/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1492436733/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-954720851/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3255615/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt121.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt121.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt121.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt121.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1896398521/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (192382601/1000000000) := imul_nn (1896398521/10000000000) (192382601/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (377108307/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (415735641/10000000000) := imul_nn (377108307/10000000000) (415735641/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1054475541/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2635091597/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-557664213/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-53898521/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (782713/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1582475/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (817843803/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (857941799/10000000000) := imul_nn (817843803/10000000000) (857941799/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1623041/9765625) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (33914289/200000000) := imul_nn (1623041/9765625) (33914289/200000000) hp16 hs16 (by norm_num)
  have hS16 : (585358977/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (873258349/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (273332779/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (28918231/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3018013/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3051605/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt123.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt123.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt123.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt123.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-14002349/200000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-13224353/200000000) := imul_px (-14002349/200000000) (-13224353/200000000) hp17 hc17 (by norm_num)
  have hi17 : (332058017/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1691639623/10000000000) := imul_nn (332058017/2000000000) (1691639623/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (445335487/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1415907873/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2206955643/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2848368863/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1457677/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2948461/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt124.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt124.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt124.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt124.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1635053247/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-801939829/5000000000) := imul_px (-1635053247/10000000000) (-801939829/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (318630811/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (676298277/10000000000) := imul_nn (318630811/5000000000) (676298277/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (147906047/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (153492011/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (568843453/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (176233357/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1410731/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1427053/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt125.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt125.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt125.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt125.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1591165007/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-780425237/5000000000) := imul_px (-1591165007/10000000000) (-780425237/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-316660637/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-148788407/2500000000) := imul_px (-316660637/5000000000) (-148788407/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-999540819/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-166457193/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2210895991/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (366189189/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (170949/1048576) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (345923/2097152) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt126.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt126.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt126.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt126.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-777787893/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-739626621/10000000000) := imul_px (-777787893/10000000000) (-739626621/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1470043923/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1437695387/10000000000) := imul_px (-1470043923/10000000000) (-1437695387/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-222166089/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1072541007/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (185213017/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2386909/16000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1327783/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2687341/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt127.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt127.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt127.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt127.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (18831503/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (336776801/10000000000) := imul_nn (18831503/625000000) (336776801/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1572572361/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-386865863/2500000000) := imul_px (-1572572361/10000000000) (-386865863/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-184503083/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-367882103/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-831720293/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-55645327/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2581811/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2613179/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt128.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt128.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt128.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt128.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1148698477/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (147984521/1250000000) := imul_nn (1148698477/10000000000) (147984521/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-129566009/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-500044343/5000000000) := imul_px (-129566009/1250000000) (-500044343/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-327326187/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (224055981/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-373649673/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1055734013/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2513251/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2544227/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (89858560987178491651/2048000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238597/524288) (3249467/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (99/16) (5435/524288) (by norm_num) hx23
  have hc23r : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982080279/5000000000) := cos_encl2 _ (99/16) (isub (9943817637/10000000000) (4982080279/5000000000) (imul_nn (2488430417/2500000000) (9954256527/10000000000) pt129.1 hd23.1 (by norm_num)) (imul_nx (-9904031/10000000000) (9904031/10000000000) pt129.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26629753/312500000) := sin_encl2 _ (99/16) (iadd (-264645959/2500000000) (-26629753/312500000) (imul_py (-477696817/5000000000) (-477671149/5000000000) pt129.2 hd23.1 (by norm_num)) (imul_px (-51595101/5000000000) (51595101/5000000000) pt129.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4982080279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-26629753/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (372399533/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (23610039/156250000) := imul_nn (372399533/2500000000) (23610039/156250000) hp23 hc23 (by norm_num)
  have hi23 : (-80265927/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-25530721/2000000000) := imul_px (-80265927/5000000000) (-25530721/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (232454389/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (979577229/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2028780219/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-591693809/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2449315/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (619979/4194304) := rpow_mid 24 (by norm_num) rp131 rp132 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (182156511393999056317/4096000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (2005/4096) (2091/4096) hx24r (by norm_num)
  have hd24 := dtrig _ (1/2) (43/4096) (by norm_num) hx24
  have hc24r : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8826155937/10000000000) := cos_encl2 _ (1/2) (isub (34082077/39062500) (8826155937/10000000000) (imul_nn (877534203/1000000000) (8775825619/10000000000) pt130.1 hd24.1 (by norm_num)) (imul_px (-25165159/5000000000) (25165159/5000000000) pt130.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (152699513/312500000) := sin_encl2 _ (1/2) (iadd (4701862171/10000000000) (152699513/312500000) (imul_nn (5992489/12500000) (4794255387/10000000000) pt130.2 hd24.1 (by norm_num)) (imul_px (-92129029/10000000000) (92129029/10000000000) pt130.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (34082077/39062500) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8826155937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4701862171/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (152699513/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1273769263/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (260926787/2000000000) := imul_nn (1273769263/10000000000) (260926787/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (343213723/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (72227853/1000000000) := imul_nn (343213723/5000000000) (72227853/1000000000) hp24 hs24 (by norm_num)
  have hS24 : (304505151/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3263788393/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1342352773/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-14409659/312500000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2389519/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2419759/16777216) := rpow_mid 25 (by norm_num) rp134 rp135 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (23062038206739564019/512000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (278031/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1097/1024) (2801/262144) (by norm_num) hx25
  have hc25r : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (30523283/62500000) := cos_encl2 _ (1097/1024) (isub (4695862573/10000000000) (30523283/62500000) (imul_nn (4789657211/10000000000) (2394965321/5000000000) pt133.1 hd25.1 (by norm_num)) (imul_px (-46897319/5000000000) (46897319/5000000000) pt133.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8829367107/10000000000) := sin_encl2 _ (1097/1024) (iadd (1745301101/2000000000) (8829367107/10000000000) (imul_nn (8777685757/10000000000) (1755637371/2000000000) pt133.2 hd25.1 (by norm_num)) (imul_px (-12795063/2500000000) (12795063/2500000000) pt133.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4695862573/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (30523283/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745301101/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8829367107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (668814947/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (704374207/10000000000) := imul_nn (668814947/10000000000) (704374207/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (248577007/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1273449691/10000000000) := imul_nn (248577007/2000000000) (1273449691/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (620971231/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (19840813/50000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-49733869/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (812340603/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-790532393/5000000000) (-1224962779/10000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-348137083/2500000000) (5686384221/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (668814947/400000000) (704374207/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (13746760557/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (13878580419/5000000000) := iadd (13746760557/10000000000) (13878580419/5000000000) (iadd (-1486806559/5000000000) (10147805663/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10861879897/2500000000) (138885691/25000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-4045837/125000000) (39631677/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (248577007/80000000) (1273449691/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (2892911409/2500000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (4961163497/2000000000) := isub (2892911409/2500000000) (4961163497/2000000000) (isub (43407887911/10000000000) (174618573/31250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (155/256) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (27/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-280649099/10000000000) (-263868397/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (4348049411/2500000000) (8914147837/5000000000) hT hi25 (by norm_num)
  have hY := iadd (3422309709/2000000000) (17564427277/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1871800113/2000000000) (4930619449/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-15855941/312500000) (-245178493/5000000000) hM hi25 (by norm_num)
  have hYI := isub (9849357551/10000000000) (1036862901/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2412414551/10000000000) (-47467041/200000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962412414551/10000000000) (-980264041721/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7106027603/2500000000) (189/64) hT h2s (by norm_num)
  have g1 := imul_py (-138227268831/10000000000) (-131123048621/10000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (1766395073/5000000000) (3760656119/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-26938895737/2000000000) (-63681196251/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1901046989/10000000000) (2080105081/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-249903348293/10000000000) (-6091777539/250000000) hw hi25 (by norm_num)
  have hZI := isub (245572148549/10000000000) (125991726687/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2257782661/5000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (9388422629/5000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7205904959/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (4144216711/2000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2257782661/5000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7205904959/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (77/128) (155/256) (14) (2419759/16777216) (2257782661/5000000000) (7205904959/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (155/256) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-101/256) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5513479/8388608) := rpow_mid 2 (by norm_num) rp66 rp67 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (19864558474050502719/2048000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1790987/524288) (1793525/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (7001/2048) (1269/524288) (by norm_num) hx2
  have hc2r : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922505681/2000000000) := cos_encl2 _ (7001/2048) (isub (-9625788603/10000000000) (-1922505681/2000000000) (imul_py (-9619172593/10000000000) (-1923828883/2000000000) pt108.1 hd2.1 (by norm_num)) (imul_nx (-661601/1000000000) (661601/1000000000) pt108.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2710117383/10000000000) := sin_encl2 _ (7001/2048) (iadd (-2756690371/10000000000) (-2710117383/10000000000) (imul_py (-2733407881/10000000000) (-2733399873/10000000000) pt108.2 hd2.1 (by norm_num)) (imul_nx (-2328249/1000000000) (2328249/1000000000) pt108.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625788603/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1922505681/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2756690371/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2710117383/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-395414109/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6300824391/10000000000) := imul_px (-395414109/625000000) (-6300824391/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-362371313/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-888214473/5000000000) := imul_px (-362371313/2000000000) (-888214473/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (229585891/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3699175609/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-362371313/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-888214473/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8626567/16777216) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (31484580274768320713/2048000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2943237/1048576) (2950907/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1439/512) (3835/1048576) (by norm_num) hx3
  have hc3r : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-590317419/625000000) := cos_encl2 _ (1439/512) (isub (-9468917027/10000000000) (-590317419/625000000) (imul_py (-9457029491/10000000000) (-59106039/62500000) pt109.1 hd3.1 (by norm_num)) (imul_px (-742971/625000000) (742971/625000000) pt109.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3284909601/10000000000) := sin_encl2 _ (1439/512) (iadd (3215712697/10000000000) (3284909601/10000000000) (imul_nn (3250300279/10000000000) (3250322019/10000000000) pt109.2 hd3.1 (by norm_num)) (imul_nx (-17293791/5000000000) (17293791/5000000000) pt109.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9468917027/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-590317419/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3215712697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3284909601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-608595067/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4835703753/10000000000) := imul_px (-608595067/1250000000) (-4835703753/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (823192397/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (168904619/1000000000) := imul_nn (823192397/5000000000) (168904619/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-29884657/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-71033009/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-165471771/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-21845689/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7247555/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (39729116948127657843/2048000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (586127/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1135/2048) (5007/1048576) (by norm_num) hx4
  have hc4r : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8528350627/10000000000) := cos_encl2 _ (1135/2048) (isub (1059749389/1250000000) (8528350627/10000000000) (imul_nn (4251562199/5000000000) (8503221341/10000000000) pt110.1 hd4.1 (by norm_num)) (imul_px (-12564643/5000000000) (12564643/5000000000) pt110.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1060645751/2000000000) := sin_encl2 _ (1135/2048) (iadd (5221962187/10000000000) (1060645751/2000000000) (imul_nn (164455171/312500000) (526262547/1000000000) pt110.2 hd4.1 (by norm_num)) (imul_px (-8120657/2000000000) (8120657/2000000000) pt110.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1059749389/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8528350627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962187/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1060645751/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3642610089/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (368414463/1000000000) := imul_nn (3642610089/10000000000) (368414463/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (280455047/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (286366359/1250000000) := imul_nn (280455047/1250000000) (286366359/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2447223809/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1273808243/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (415633721/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (550887029/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6331631/16777216) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (92248152826931832939/4096000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481285/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7531/2048) (699/131072) (by norm_num) hx5
  have hc5r : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8572011141/10000000000) := cos_encl2 _ (7531/2048) (isub (-345062899/400000000) (-8572011141/10000000000) (imul_py (-8599352951/10000000000) (-1719846133/2000000000) pt111.1 hd5.1 (by norm_num)) (imul_nx (-6804881/2500000000) (6804881/2500000000) pt111.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5058098173/10000000000) := sin_encl2 _ (7531/2048) (iadd (-5149890539/10000000000) (-5058098173/10000000000) (imul_py (-5104030647/10000000000) (-1020791613/2000000000) pt111.2 hd5.1 (by norm_num)) (imul_nx (-11464973/2500000000) (11464973/2500000000) pt111.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-345062899/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8572011141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149890539/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-5058098173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-813905503/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-401844189/1250000000) := imul_px (-813905503/2500000000) (-401844189/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-971770483/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-94846697/500000000) := imul_px (-971770483/5000000000) (-94846697/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-808398203/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-333568513/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (134627639/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9581693/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5669879/16777216) := rpow_mid 6 (by norm_num) rp74 rp75 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (102698277497690894357/4096000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631303/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12757/2048) (1593/262144) (by norm_num) hx6
  have hc6r : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994308181/5000000000) := cos_encl2 _ (12757/2048) (isub (9981850209/10000000000) (4994308181/5000000000) (imul_nn (9985141101/10000000000) (998532547/1000000000) pt112.1 hd6.1 (by norm_num)) (imul_nx (-822723/2500000000) (822723/2500000000) pt112.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-24043/500000) := sin_encl2 _ (12757/2048) (iadd (-602227909/10000000000) (-24043/500000) (imul_py (-108309791/2000000000) (-270769477/5000000000) pt112.2 hd6.1 (by norm_num)) (imul_px (-30339477/5000000000) (30339477/5000000000) pt112.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9981850209/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994308181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-602227909/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-24043/500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3349846643/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (843916031/2500000000) := imul_nn (3349846643/10000000000) (843916031/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-203523599/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-32274723/2000000000) := imul_px (-203523599/10000000000) (-32274723/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (63536211/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1354263549/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1722399/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (145240561/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5164635/16777216) := rpow_mid 7 (by norm_num) rp76 rp77 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (111533732013349841143/4096000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1099445/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1077/512) (3403/524288) (by norm_num) hx7
  have hc7r : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2511378579/5000000000) := cos_encl2 _ (1077/512) (isub (-2567344919/5000000000) (-2511378579/5000000000) (imul_py (-507877699/1000000000) (-2539335003/5000000000) pt113.1 hd7.1 (by norm_num)) (imul_px (-3494553/625000000) (3494553/625000000) pt113.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8647256719/10000000000) := sin_encl2 _ (1077/512) (iadd (8581145549/10000000000) (8647256719/10000000000) (imul_nn (1722822081/2000000000) (8614291863/10000000000) pt113.2 hd7.1 (by norm_num)) (imul_nx (-4120607/1250000000) (4120607/1250000000) pt113.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2567344919/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2511378579/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145549/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8647256719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-790321793/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-767238507/5000000000) := imul_px (-790321793/5000000000) (-767238507/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (327697771/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (665484737/2500000000) := imul_nn (327697771/1250000000) (665484737/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (480402427/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (293512521/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (19942861/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2807179509/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4763513/16777216) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (119187350844409568617/4096000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4172895/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1017/256) (7263/1048576) (by norm_num) hx8
  have hc8r : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689580693/10000000000) := cos_encl2 _ (1017/256) (isub (-135841359/200000000) (-6689580693/10000000000) (imul_py (-3370452587/5000000000) (-6740743469/10000000000) pt114.1 hd8.1 (by norm_num)) (imul_nx (-6395347/1250000000) (6395347/1250000000) pt114.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1834904793/2500000000) := sin_encl2 _ (1017/256) (iadd (-3716589309/5000000000) (-1834904793/2500000000) (imul_py (-7386487491/10000000000) (-7386310299/10000000000) pt114.2 hd8.1 (by norm_num)) (imul_nx (-46691127/10000000000) (46691127/10000000000) pt114.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-135841359/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689580693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716589309/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1834904793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-15427639/80000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1883988467/10000000000) := imul_px (-15427639/80000000) (-1883988467/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-131905239/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-413411797/2000000000) := imul_px (-131905239/625000000) (-413411797/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-967650021/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-709938383/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27637649/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (185030131/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2217819/8388608) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (31484580274781618257/1024000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943237/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1439/256) (3835/524288) (by norm_num) hx9
  have hc9r : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1983012417/2500000000) := cos_encl2 _ (1439/256) (isub (1568380409/2000000000) (1983012417/2500000000) (imul_nn (7886870357/10000000000) (1971770339/2500000000) pt115.1 hd9.1 (by norm_num)) (imul_nx (-5621039/1250000000) (5621039/1250000000) pt115.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3044911139/5000000000) := sin_encl2 _ (1439/256) (iadd (-620536973/1000000000) (-3044911139/5000000000) (imul_py (-6147678237/10000000000) (-6147513771/10000000000) pt115.2 hd9.1 (by norm_num)) (imul_px (-57691493/10000000000) (57691493/10000000000) pt115.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1568380409/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1983012417/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-620536973/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3044911139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1027778879/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (524277999/2500000000) := imul_nn (1027778879/5000000000) (524277999/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-410151091/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1596294031/10000000000) := imul_px (-410151091/2500000000) (-1596294031/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1087907737/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1387173613/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-59920099/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-856173507/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2080757/8388608) := rpow_mid 10 (by norm_num) rp82 rp83 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (13197726977508608587/409600000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (843819/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (13/16) (8149/1048576) (by norm_num) hx10
  have hc10r : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (433329833/625000000) := cos_encl2 _ (13/16) (isub (6820226249/10000000000) (433329833/625000000) (imul_nn (3438323977/5000000000) (6876855623/10000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-11284341/2000000000) (11284341/2000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656764991/5000000000) := sin_encl2 _ (13/16) (iadd (3603211941/5000000000) (3656764991/5000000000) (imul_nn (7259867311/10000000000) (7260086553/10000000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-53443429/10000000000) (53443429/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (433329833/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3603211941/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656764991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1676577189/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (429942171/2500000000) := imul_nn (1676577189/10000000000) (429942171/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1771513943/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (453522167/2500000000) := imul_nn (1771513943/10000000000) (453522167/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1382242463/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3106942297/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (573111963/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (957915161/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1964081/8388608) := rpow_mid 11 (by norm_num) rp84 rp85 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (68720081675465262289/2048000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2242227/1048576) (2259277/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1099/512) (8525/1048576) (by norm_num) hx11
  have hc11r : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343936057/2500000000) := cos_encl2 _ (1099/512) (isub (-5512317181/10000000000) (-1343936057/2500000000) (imul_py (-5444120667/10000000000) (-2721970371/5000000000) pt117.1 hd11.1 (by norm_num)) (imul_px (-34098257/5000000000) (34098257/5000000000) pt117.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686488059/2000000000) := sin_encl2 _ (1099/512) (iadd (2085910217/2500000000) (1686488059/2000000000) (imul_nn (838790197/1000000000) (8388179193/10000000000) pt117.2 hd11.1 (by norm_num)) (imul_nx (-22130551/5000000000) (22130551/5000000000) pt117.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5512317181/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1343936057/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2085910217/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1686488059/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-645317879/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-623461509/5000000000) := imul_px (-645317879/5000000000) (-623461509/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1935337213/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1974343749/10000000000) := imul_nn (1935337213/10000000000) (1974343749/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (92115573/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1860019279/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (313556147/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (293225891/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3726573/16777216) := rpow_mid 12 (by norm_num) rp86 rp87 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (142427394445845089971/4096000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759711/524288) (1768481/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6891/2048) (4385/524288) (by norm_num) hx12
  have hc12r : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866596867/5000000000) := cos_encl2 _ (6891/2048) (isub (-4885276831/5000000000) (-4866596867/5000000000) (imul_py (-4876022121/5000000000) (-4875851577/5000000000) pt118.1 hd12.1 (by norm_num)) (imul_nx (-925471/500000000) (925471/500000000) pt118.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1065709431/5000000000) := sin_encl2 _ (6891/2048) (iadd (-2294623077/10000000000) (-1065709431/5000000000) (imul_py (-276632459/1250000000) (-2212982267/10000000000) pt118.2 hd12.1 (by norm_num)) (imul_nx (-16312681/2000000000) (16312681/2000000000) pt118.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885276831/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866596867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2294623077/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1065709431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-271280717/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-107053049/500000000) := imul_px (-271280717/1250000000) (-107053049/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-50968411/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-468859233/10000000000) := imul_px (-50968411/1000000000) (-468859233/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-87049571/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-281041701/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (999382533/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2463399677/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1775139/8388608) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (147015202321569152883/4096000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693799/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9185/2048) (8921/1048576) (by norm_num) hx13
  have hc13r : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355289/5000000000) := cos_encl2 _ (9185/2048) (isub (-1169280739/5000000000) (-1086355289/5000000000) (imul_py (-1127838423/5000000000) (-225559521/1000000000) pt119.1 hd13.1 (by norm_num)) (imul_nx (-10360579/1250000000) (10360579/1250000000) pt119.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4861365861/5000000000) := sin_encl2 _ (9185/2048) (iadd (-9761465677/10000000000) (-4861365861/5000000000) (imul_py (-974227499/1000000000) (-9741922409/10000000000) pt119.2 hd13.1 (by norm_num)) (imul_nx (-19190687/10000000000) (19190687/10000000000) pt119.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1169280739/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761465677/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4861365861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-494870149/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-3556169/78125000) := imul_px (-494870149/10000000000) (-3556169/78125000) hp13 hc13 (by norm_num)
  have hi13 : (-2065653613/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1018471287/5000000000) := imul_px (-2065653613/10000000000) (-1018471287/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1191266717/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-736231333/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-66888547/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (426457103/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1697249/8388608) := rpow_mid 14 (by norm_num) rp90 rp91 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (1890785612018799743/51200000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5780865/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11309/2048) (9343/1048576) (by norm_num) hx14
  have hc14r : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (114085359/156250000) := cos_encl2 _ (11309/2048) (isub (3589125381/5000000000) (114085359/156250000) (imul_nn (723971317/1000000000) (905000071/1250000000) pt120.1 hd14.1 (by norm_num)) (imul_nx (-7682801/1250000000) (7682801/1250000000) pt120.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-683321559/1000000000) := sin_encl2 _ (11309/2048) (iadd (-3481254409/5000000000) (-683321559/1000000000) (imul_py (-1379599823/2000000000) (-6897725293/10000000000) pt120.2 hd14.1 (by norm_num)) (imul_px (-64509703/10000000000) (64509703/10000000000) pt120.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3589125381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (114085359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3481254409/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-683321559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1437462469/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (184661161/1250000000) := imul_nn (1437462469/10000000000) (184661161/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1408709423/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-684184161/5000000000) := imul_px (-1408709423/10000000000) (-684184161/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (30774469/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (148211591/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-147559797/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-941911219/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (813905/4194304) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (155217313376521549907/4096000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (205081/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (419/2048) (9447/1048576) (by norm_num) hx15
  have hc15r : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9809747887/10000000000) := cos_encl2 _ (419/2048) (isub (1954548533/2000000000) (9809747887/10000000000) (imul_nn (4895523293/5000000000) (4895721983/5000000000) pt121.1 hd15.1 (by norm_num)) (imul_px (-18303921/10000000000) (18303921/10000000000) pt121.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1059935203/5000000000) := sin_encl2 _ (419/2048) (iadd (1943358637/10000000000) (1059935203/5000000000) (imul_nn (1015786647/5000000000) (2031655749/10000000000) pt121.2 hd15.1 (by norm_num)) (imul_px (-88214657/10000000000) (88214657/10000000000) pt121.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1954548533/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9809747887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1943358637/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1059935203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1876443789/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (19035823/100000000) := imul_nn (1876443789/10000000000) (19035823/100000000) hp15 hc15 (by norm_num)
  have hi15 : (373140209/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (411361009/10000000000) := imul_nn (373140209/10000000000) (411361009/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2122639541/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (528928051/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1102457761/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-53055021/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3130857/16777216) := rpow_mid 16 (by norm_num) rp94 rp95 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (79458233896281853457/2048000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152051/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2269/2048) (9677/1048576) (by norm_num) hx16
  have hc16r : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4547899609/10000000000) := cos_encl2 _ (2269/2048) (isub (438255853/1000000000) (4547899609/10000000000) (imul_nn (558141749/1250000000) (4465324147/10000000000) pt122.1 hd16.1 (by norm_num)) (imul_px (-41287731/5000000000) (41287731/5000000000) pt122.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449444187/500000000) := sin_encl2 _ (2269/2048) (iadd (4453042187/5000000000) (449444187/500000000) (imul_nn (447364677/500000000) (4473837287/5000000000) pt122.2 hd16.1 (by norm_num)) (imul_px (-20604583/5000000000) (20604583/5000000000) pt122.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (438255853/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4547899609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4453042187/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (449444187/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (202258467/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (848700007/10000000000) := imul_nn (202258467/2500000000) (848700007/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (82204537/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1677448129/10000000000) := imul_nn (82204537/500000000) (1677448129/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2931673409/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1746670131/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (541632979/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1146897919/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1509009/8388608) := rpow_mid 17 (by norm_num) rp96 rp97 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (40597822310304063623/1024000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2041781/1048576) (2061387/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4007/2048) (9803/1048576) (by norm_num) hx17
  have hc17r : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-459465853/1250000000) := cos_encl2 _ (4007/2048) (isub (-1924564561/5000000000) (-459465853/1250000000) (imul_py (-1881255093/5000000000) (-23514661/62500000) pt123.1 hd17.1 (by norm_num)) (imul_px (-10827367/1250000000) (10827367/1250000000) pt123.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9300352879/10000000000) := sin_encl2 _ (4007/2048) (iadd (9229597549/10000000000) (9300352879/10000000000) (imul_nn (4632386383/5000000000) (4632588831/5000000000) pt123.2 hd17.1 (by norm_num)) (imul_nx (-35175217/10000000000) (35175217/10000000000) pt123.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1924564561/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-459465853/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9229597549/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9300352879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-17310293/250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-163485031/2500000000) := imul_px (-17310293/250000000) (-163485031/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (41050413/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (26140951/156250000) := imul_nn (41050413/250000000) (26140951/156250000) hp17 hs17 (by norm_num)
  have hS17 : (2239261689/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1419700069/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2183649499/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2819918783/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2915359/16777216) := rpow_mid 18 (by norm_num) rp98 rp99 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (20708429755910069251/512000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880013/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5645/2048) (10227/1048576) (by norm_num) hx18
  have hc18r : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922997189/1000000000) := cos_encl2 _ (5645/2048) (isub (-465185761/500000000) (-922997189/1000000000) (imul_py (-9267063939/10000000000) (-9266623171/10000000000) pt124.1 hd18.1 (by norm_num)) (imul_px (-36651281/10000000000) (36651281/10000000000) pt124.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (962061417/2500000000) := sin_encl2 _ (5645/2048) (iadd (366729937/1000000000) (962061417/2500000000) (imul_nn (3757683151/10000000000) (3757861887/10000000000) pt124.2 hd18.1 (by norm_num)) (imul_nx (-90383781/10000000000) (90383781/10000000000) pt124.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-465185761/500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-922997189/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (366729937/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (962061417/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-161669671/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-63434909/400000000) := imul_px (-161669671/1000000000) (-63434909/400000000) hp18 hc18 (by norm_num)
  have hi18 : (78763377/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (334352781/5000000000) := imul_nn (78763377/1250000000) (334352781/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (622564979/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1253527413/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (562751303/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (697724869/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2821467/16777216) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (168766408968828906183/4096000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3673503/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7195/2048) (10337/1048576) (by norm_num) hx19
  have hc19r : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29003941/31250000) := cos_encl2 _ (7195/2048) (isub (-4676651639/5000000000) (-29003941/31250000) (imul_py (-372700343/400000000) (-9317055823/10000000000) pt125.1 hd19.1 (by norm_num)) (imul_nx (-35794703/10000000000) (35794703/10000000000) pt125.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221184553/625000000) := sin_encl2 _ (7195/2048) (iadd (-930708933/2500000000) (-221184553/625000000) (imul_py (-907745627/2500000000) (-453850759/1250000000) pt125.2 hd19.1 (by norm_num)) (imul_nx (-11481653/1250000000) (11481653/1250000000) pt125.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676651639/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-29003941/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-930708933/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-221184553/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-786484377/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1543000721/10000000000) := imul_px (-786484377/5000000000) (-1543000721/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-125215747/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-294173751/5000000000) := imul_px (-125215747/2000000000) (-294173751/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-38016151/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-72368327/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (109383889/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2900276843/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2703363/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2735189/16777216) := rpow_mid 20 (by norm_num) rp102 rp103 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (171706386723240109533/4096000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2223769/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4333/1024) (5273/524288) (by norm_num) hx20
  have hc20r : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4536760811/10000000000) := cos_encl2 _ (4333/1024) (isub (-18419239/39062500) (-4536760811/10000000000) (imul_py (-925231997/2000000000) (-462592601/1000000000) pt126.1 hd20.1 (by norm_num)) (imul_nx (-89165199/10000000000) (89165199/10000000000) pt126.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818611859/10000000000) := sin_encl2 _ (4333/1024) (iadd (-2228028747/2500000000) (-8818611859/10000000000) (imul_py (-4432793809/5000000000) (-8865139229/10000000000) pt126.2 hd20.1 (by norm_num)) (imul_nx (-4652737/1000000000) (4652737/1000000000) pt126.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-18419239/39062500) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4536760811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2228028747/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818611859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-384369659/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-9137773/125000000) := imul_px (-384369659/5000000000) (-9137773/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-363235457/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-355242327/2500000000) := imul_px (-363235457/2500000000) (-355242327/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1719143093/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-255123787/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (45920997/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (295861507/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2624171/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2655571/16777216) := rpow_mid 21 (by norm_num) rp104 rp105 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (174502892562939443477/4096000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5142127/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (629/128) (10641/1048576) (by norm_num) hx21
  have hc21r : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2102515877/10000000000) := cos_encl2 _ (629/128) (isub (1903565229/10000000000) (2102515877/10000000000) (imul_nn (2002988981/10000000000) (16024737/80000000) pt127.1 hd21.1 (by norm_num)) (imul_nx (-12427969/1250000000) (12427969/1250000000) pt127.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977649533/1000000000) := sin_encl2 _ (629/128) (iadd (-4908827381/5000000000) (-977649533/1000000000) (imul_py (-4898663643/5000000000) (-4898411403/5000000000) pt127.2 hd21.1 (by norm_num)) (imul_px (-5081869/2500000000) (5081869/2500000000) pt127.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1903565229/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (2102515877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4908827381/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-977649533/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (297741929/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (332795393/10000000000) := imul_nn (297741929/10000000000) (332795393/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1553981261/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-95573051/625000000) := imul_px (-1553981261/10000000000) (-95573051/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-355350291/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-137539951/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-819245309/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-49861281/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2550825/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (322727/2097152) := rpow_mid 22 (by norm_num) rp106 rp107 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (177169280299084548241/4096000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824947/1048576) (5846605/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5699/1024) (10829/1048576) (by norm_num) hx22
  have hc22r : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1900189977/2500000000) := cos_encl2 _ (5699/1024) (isub (298580531/400000000) (1900189977/2500000000) (imul_nn (7532435739/10000000000) (1883209361/2500000000) pt128.1 hd22.1 (by norm_num)) (imul_nx (-2122577/312500000) (2122577/312500000) pt128.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-812351481/1250000000) := sin_encl2 _ (5699/1024) (iadd (-1330950183/2000000000) (-812351481/1250000000) (imul_py (-6576956747/10000000000) (-102759469/156250000) pt128.2 hd22.1 (by norm_num)) (imul_px (-9724271/1250000000) (9724271/1250000000) pt128.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (298580531/400000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1900189977/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1330950183/2000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-812351481/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1134912197/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (9138027/78125000) := imul_nn (1134912197/10000000000) (9138027/78125000) hp22 hc22 (by norm_num)
  have hi22 : (-102408781/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-988085969/10000000000) := imul_px (-102408781/1000000000) (-988085969/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-286488967/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (481967701/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1843333119/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-4151789/40000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (77583/524288) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (314157/2097152) := rpow_mid 23 (by norm_num) rp136 rp137 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (89858560987178491651/2048000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3238597/524288) (3249467/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (99/16) (5435/524288) (by norm_num) hx23
  have hc23r : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982080279/5000000000) := cos_encl2 _ (99/16) (isub (9943817637/10000000000) (4982080279/5000000000) (imul_nn (2488430417/2500000000) (9954256527/10000000000) pt129.1 hd23.1 (by norm_num)) (imul_nx (-9904031/10000000000) (9904031/10000000000) pt129.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26629753/312500000) := sin_encl2 _ (99/16) (iadd (-264645959/2500000000) (-26629753/312500000) (imul_py (-477696817/5000000000) (-477671149/5000000000) pt129.2 hd23.1 (by norm_num)) (imul_px (-51595101/5000000000) (51595101/5000000000) pt129.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9943817637/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4982080279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-264645959/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-26629753/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (294292909/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1492648501/10000000000) := imul_nn (294292909/2000000000) (1492648501/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-39644423/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-126099617/10000000000) := imul_px (-39644423/2500000000) (-126099617/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (592487789/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (987308101/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2001910811/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1164046867/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-779047799/10000000000) (-92576217/2000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-14013375677/5000000000) (-16288982977/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (6768736907/2000000000) (34330915523/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (2518942691/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (17579051461/10000000000) := iadd (2518942691/5000000000) (17579051461/10000000000) (iadd (-28805799153/10000000000) (-8375932031/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16581846973/10000000000) (6911156707/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (454705807/10000000000) (6318531/80000000) hM hI23 (by norm_num)
  have f3 := icmul (-911821729/2500000000) (-2900291191/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (18692321789/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (30837207937/10000000000) := isub (18692321789/10000000000) (30837207937/10000000000) (isub (7896015299/5000000000) (27189921021/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (155/256) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (27/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-588896479/10000000000) (-574790837/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-277510961/1250000000) (-882281707/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-2808984167/10000000000) (-2339354251/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (10295402017/5000000000) (10448539507/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (24628831/5000000000) (3910241/625000000) hM hi23 (by norm_num)
  have hYI := isub (10264120089/5000000000) (2605977669/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-480834961/2000000000) (-147819519/625000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392480834961/2000000000) (-122532490231/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (7379336357/2500000000) (49/16) hT h2s (by norm_num)
  have g1 := imul_py (-73229491247/2500000000) (-36060442997/1250000000) hw hr23 (by norm_num)
  have g2 := imul_px (-242822091/5000000000) (-74442519/2000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-29340360917/1000000000) (-288855756571/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (173734909/400000000) (914247207/2000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (24722080141/10000000000) (15559676241/5000000000) hw hi23 (by norm_num)
  have hZI := isub (-26775979757/10000000000) (-10075422053/5000000000) g3 g4 (by norm_num)
  have hPR2 : (160765811/312500000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (17936964717/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8171396693/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (2562509693/1250000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (160765811/312500000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8171396693/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (155/256) (39/64) (14) (314157/2097152) (160765811/312500000) (8171396693/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (157/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-99/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3166577011/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6307899439/10000000000) := imul_px (-3166577011/5000000000) (-6307899439/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1720417521/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1685662263/10000000000) := imul_px (-1720417521/10000000000) (-1685662263/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1833422989/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3692100561/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1720417521/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1685662263/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt141.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt141.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-24058643/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2388801463/5000000000) := imul_px (-24058643/50000000) (-2388801463/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1741828823/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1786139411/10000000000) := imul_nn (1741828823/10000000000) (1786139411/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-572441311/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-217100473/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10705651/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (25119287/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt144.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3684573759/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3725293531/10000000000) := imul_nn (3684573759/10000000000) (3725293531/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2129195039/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2176352741/10000000000) := imul_nn (2129195039/10000000000) (2176352741/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2539691137/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1319895583/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2150606341/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2276829889/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1646927947/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-650765863/2000000000) := imul_px (-1646927947/5000000000) (-650765863/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1828500869/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-178195031/1000000000) := imul_px (-1828500869/10000000000) (-178195031/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-754164757/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-614038149/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2516449/78125000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (494879579/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3317392163/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3344359017/10000000000) := imul_nn (3317392163/10000000000) (3344359017/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-159763827/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-277345127/10000000000) := imul_px (-159763827/5000000000) (-277345127/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1281613703/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (682580217/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1288909/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (54383613/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt153.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1466656329/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-710184149/5000000000) := imul_px (-1466656329/10000000000) (-710184149/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (265969479/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2699130141/10000000000) := imul_nn (265969479/1000000000) (2699130141/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1096571077/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (130995257/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (83196019/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2916664593/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1996217123/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-390421147/2000000000) := imul_px (-1996217123/10000000000) (-390421147/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-251825793/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1970604079/10000000000) := imul_px (-251825793/1250000000) (-1970604079/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-449823023/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-128430633/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (80958283/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (473030257/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt159.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (393199653/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1003943243/5000000000) := imul_nn (393199653/2000000000) (1003943243/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-21429529/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-417674673/2500000000) := imul_px (-21429529/125000000) (-417674673/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1066352219/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1365733321/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-133337007/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-362319089/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1740942469/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (356564217/2000000000) := imul_nn (1740942469/10000000000) (356564217/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (838693437/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (859831389/5000000000) := imul_nn (838693437/5000000000) (859831389/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (87727959/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1574277203/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (305345409/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (4975123/50000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-592711923/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-285571577/2500000000) := imul_px (-592711923/5000000000) (-285571577/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1975179713/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (503179043/2500000000) := imul_nn (1975179713/10000000000) (503179043/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (810935421/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1003134049/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2585870531/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (751935193/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2169722029/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2142505779/10000000000) := imul_px (-2169722029/10000000000) (-2142505779/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-49781187/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-35918527/1000000000) := imul_px (-49781187/1250000000) (-35918527/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-547851187/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-136237681/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (437524207/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1324277751/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt171.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-592822081/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-552719913/10000000000) := imul_px (-592822081/10000000000) (-552719913/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1009676033/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-248672651/1250000000) := imul_px (-1009676033/5000000000) (-248672651/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-285168317/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-344478797/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (168268969/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (329587147/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1349401047/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (694705043/5000000000) := imul_nn (1349401047/10000000000) (694705043/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-366696999/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-14273619/100000000) := imul_px (-366696999/2500000000) (-14273619/100000000) hp14 hs14 (by norm_num)
  have hS14 : (208727779/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (175113123/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1298519027/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-384093803/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (937797053/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (190091441/1000000000) := imul_nn (937797053/5000000000) (190091441/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (268333139/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (306004679/10000000000) := imul_nn (268333139/10000000000) (306004679/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (416864377/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1300683451/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-32193309/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-462182927/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt180.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt180.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (444443099/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (7425041/80000000) := imul_nn (444443099/5000000000) (7425041/80000000) hp16 hc16 (by norm_num)
  have hi16 : (1578579689/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (806324659/5000000000) := imul_nn (1578579689/10000000000) (806324659/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2973208083/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3529497027/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (548393801/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1150466391/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp184 rp185 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-591748583/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-69211757/1250000000) := imul_px (-591748583/10000000000) (-69211757/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1659324407/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1688769013/10000000000) := imul_nn (1659324407/10000000000) (1688769013/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (4762919/20000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2975802971/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (34495597/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (709808851/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp187 rp188 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt186.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt186.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-779968357/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-15282047/100000000) := imul_px (-779968357/5000000000) (-15282047/100000000) hp18 hc18 (by norm_num)
  have hi18 : (142461277/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (750627733/10000000000) := imul_nn (142461277/2000000000) (750627733/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (410761393/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1447598271/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2920024593/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3589863137/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt189.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt189.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt189.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt189.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-317292567/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1558373639/10000000000) := imul_px (-317292567/2000000000) (-1558373639/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-105614407/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-491562729/10000000000) := imul_px (-105614407/2000000000) (-491562729/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-764940049/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-13846921/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1195976279/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (387287551/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (42838911/10000000000) (298804707/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (133697067/40000000) (10828733903/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-6028558773/2000000000) (-29609099141/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (831077949/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (7002320589/5000000000) := iadd (831077949/2500000000) (7002320589/5000000000) (iadd (33467105661/10000000000) (43613740319/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5347016849/5000000000) (-1547934317/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1210273597/10000000000) (-925012903/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2006673733/2000000000) (-9339691851/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-26833059/625000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1939141589/2000000000) := isub (-26833059/625000000) (1939141589/2000000000) (isub (-1953804159/2000000000) (-4220759/125000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (157/256) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (29/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (120530461/2000000000) (123942409/2000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-369128283/500000000) (-6868917079/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-1355982671/2000000000) (-3124602517/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1386194173/625000000) (-2722017627/1250000000) hT hr19 (by norm_num)
  have v2 := imul_nx (47524131/2500000000) (206278139/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-22385384907/10000000000) (-1098311877/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2395629883/10000000000) (-1178283691/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956862431169/10000000000) (-1954980707167/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30567321777/10000000000) (31673946381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7616475997/250000000) (155224476013/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1672612533/10000000000) (-1502575611/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (302986427347/10000000000) (61789275283/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2512476939/5000000000) (-4763530847/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (19219913031/2000000000) (826691461/80000000) hw hi19 (by norm_num)
  have hZI := isub (-108361386503/10000000000) (-50431548001/5000000000) g3 g4 (by norm_num)
  have hPR2 : (972225269/1250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (18749625823/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5039260293/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (20446018399/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (972225269/1250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5039260293/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (39/64) (157/256) (57263/4096) (2789201/16777216) (972225269/1250000000) (5039260293/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (157/256) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-99/256) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10967407/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3158014953/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1258168559/2000000000) := imul_px (-3158014953/5000000000) (-1258168559/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1715765711/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-168110421/1000000000) := imul_px (-1715765711/10000000000) (-168110421/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1841985047/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (741831441/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1715765711/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-168110421/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8552843/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt141.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt141.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2395561767/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2378572127/5000000000) := imul_px (-2395561767/5000000000) (-2378572127/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (433592489/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (17784907/100000000) := imul_nn (433592489/2500000000) (17784907/100000000) hp3 hs3 (by norm_num)
  have hS3 : (-6919709/62500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1047987049/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3720849/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9738649/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7169485/16777216) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt144.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (366467459/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3705175103/10000000000) := imul_nn (366467459/1000000000) (3705175103/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1058847979/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2164599361/10000000000) := imul_nn (1058847979/5000000000) (2164599361/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (51150423/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1328594027/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2136300203/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2261985851/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6252517/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3273213113/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3233436783/10000000000) := imul_px (-3273213113/10000000000) (-3233436783/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1817041551/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-885391199/5000000000) := imul_px (-1817041551/10000000000) (-885391199/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-715691963/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-576248729/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (79814663/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (491203453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5591065/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3294254327/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (664206729/2000000000) := imul_nn (3294254327/10000000000) (664206729/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-63459819/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-137705363/5000000000) := imul_px (-63459819/2000000000) (-137705363/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (644640591/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (686196229/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1959557/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (215792727/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2543357/8388608) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt153.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1455550089/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-352403147/2500000000) := imul_px (-1455550089/10000000000) (-352403147/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1319777153/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1339345503/5000000000) := imul_nn (1319777153/5000000000) (1339345503/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (44920491/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (166896541/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2641513863/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2894483733/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (146461/524288) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1980067753/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-968156763/5000000000) := imul_px (-1980067753/10000000000) (-968156763/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-999154103/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-977331111/5000000000) := imul_px (-999154103/5000000000) (-977331111/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-428527739/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-300570599/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (643205657/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (939821511/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4360147/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt159.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (194919629/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (497681659/2500000000) := imul_nn (194919629/1000000000) (497681659/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-849855497/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1656420431/10000000000) := imul_px (-849855497/5000000000) (-1656420431/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (273035203/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (694792719/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1056505337/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-17914973/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4087323/16777216) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (862676789/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (220857189/1250000000) := imul_nn (862676789/5000000000) (220857189/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (831183539/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1704264731/10000000000) := imul_nn (831183539/5000000000) (1704264731/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (281749439/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (63128859/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (605861741/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (987665811/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3855259/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1174372087/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-226327327/2000000000) := imul_px (-1174372087/10000000000) (-226327327/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (978382437/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (199395153/1000000000) := imul_nn (978382437/5000000000) (199395153/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1643122303/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (404961263/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (512525323/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2981617341/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1827463/8388608) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2148763081/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-132613093/625000000) := imul_px (-2148763081/10000000000) (-132613093/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-39440251/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-355715593/10000000000) := imul_px (-39440251/1000000000) (-355715593/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-252820389/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-97003173/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (433644821/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (656475437/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3479843/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt171.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-586912049/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-547209611/10000000000) := imul_px (-586912049/10000000000) (-547209611/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1999220501/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-492387053/2500000000) := imul_px (-1999220501/10000000000) (-492387053/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1092552827/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-40263299/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (42250901/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2563881/39062500) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (831307/4194304) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1335561787/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (343790169/2500000000) := imul_nn (1335561787/10000000000) (343790169/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1451745019/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-282544617/2000000000) := imul_px (-1451745019/10000000000) (-282544617/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (759403/31250000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (182736973/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-256548283/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-756369549/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1593733/8388608) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1855857613/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (470227979/2500000000) := imul_nn (1855857613/10000000000) (470227979/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (10620381/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (12111389/400000000) := imul_nn (10620381/400000000) (12111389/400000000) hp15 hs15 (by norm_num)
  have hS15 : (2098866573/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (81620619/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-101723189/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-56698103/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3063769/16777216) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt180.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt180.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (879311077/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (183626479/2000000000) := imul_nn (879311077/10000000000) (183626479/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1561575159/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1595278013/10000000000) := imul_nn (1561575159/10000000000) (1595278013/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (59563553/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3529992203/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (544343269/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1141693189/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1475975/8388608) := rpow_mid 17 (by norm_num) rp222 rp223 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-585235743/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-547599931/10000000000) := imul_px (-585235743/10000000000) (-547599931/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (82053069/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (835091131/5000000000) := imul_nn (82053069/500000000) (835091131/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2392941907/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (186399517/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2185404649/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2811875451/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2850265/16777216) := rpow_mid 18 (by norm_num) rp224 rp225 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt186.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt186.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-192802931/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-377761869/2500000000) := imul_px (-192802931/1250000000) (-377761869/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (704309289/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (92775063/1250000000) := imul_nn (704309289/10000000000) (92775063/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (850518459/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (367836199/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1444856969/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (710815191/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (344663/2097152) := rpow_mid 19 (by norm_num) rp226 rp227 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt189.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt189.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt189.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt189.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-784160109/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-192569043/1250000000) := imul_px (-784160109/5000000000) (-192569043/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-522033061/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-242970651/5000000000) := imul_px (-522033061/10000000000) (-242970651/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-717801759/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-17301887/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2367680877/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3068134653/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (13246757/5000000000) (277587399/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (4135637899/1250000000) (42893211581/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-14899042071/5000000000) (-3658811817/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (828378141/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3475076111/2500000000) := iadd (828378141/2500000000) (3475076111/2500000000) (iadd (16555798353/5000000000) (2158539949/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1254378727/1250000000) (-967080863/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-593252599/5000000000) (-181275567/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-9918628159/10000000000) (-4616442369/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (104232757/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5069026247/5000000000) := isub (104232757/10000000000) (5069026247/5000000000) (isub (-9128651981/10000000000) (43884867/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (157/256) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (29/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (294871347/5000000000) (121299767/2000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-7298139447/10000000000) (-3395182661/5000000000) hT hi19 (by norm_num)
  have hY := iadd (-6708396753/10000000000) (-6183866487/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5481367227/2500000000) (-21527112783/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (46506101/2500000000) (201879973/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-22127348881/10000000000) (-21713137187/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1193389893/5000000000) (-469543457/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122303348817/625000000) (-195497185707/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (24733603/7812500) (32766151429/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (150586823843/5000000000) (306897303487/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1710501433/10000000000) (-1538442143/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (299463146253/10000000000) (9542464417/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-321173861/625000000) (-4877236489/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (95000156959/10000000000) (51077113243/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-53646504131/5000000000) (-12484674181/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3859440329/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (18593796073/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (524510899/500000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (648864631/312500000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3859440329/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (524510899/500000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (157/256) (79/128) (57263/4096) (344663/2097152) (3859440329/5000000000) (524510899/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (157/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-99/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5483701/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp139 rp140 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt228.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt228.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt228.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt228.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6325029103/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-787405203/1250000000) := imul_px (-6325029103/10000000000) (-787405203/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-219002777/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-857871007/5000000000) := imul_px (-219002777/1250000000) (-857871007/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3674970897/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (462594797/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-219002777/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-857871007/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4276419/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt229.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt229.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt229.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt229.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2411780591/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2394831039/5000000000) := imul_px (-2411780591/5000000000) (-2394831039/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1709073461/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1753261071/10000000000) := imul_nn (1709073461/10000000000) (1753261071/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-229718057/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-544451851/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-8589751/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (37519057/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (896185/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (114520003/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3704967389/10000000000) := imul_nn (114520003/312500000) (3704967389/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (432797957/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (552528307/2500000000) := imul_nn (432797957/2000000000) (552528307/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2516049811/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2616063687/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (212104103/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (449526457/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (195391/524288) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt231.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt231.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt231.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt231.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3274647869/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3233877733/10000000000) := imul_px (-3274647869/10000000000) (-3233877733/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-372800331/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1816576403/10000000000) := imul_px (-372800331/2000000000) (-1816576403/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-379299029/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-308907023/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (411263/16000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (215527941/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1397765/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt232.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt232.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt232.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt232.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1660454157/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1673689133/5000000000) := imul_nn (1660454157/5000000000) (1673689133/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-14002381/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-119358423/5000000000) := imul_px (-14002381/500000000) (-119358423/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (160144391/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (136478211/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-4601649/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (48084759/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5086709/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp154 rp155 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt233.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt233.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt233.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt233.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1501926749/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-363872967/2500000000) := imul_px (-1501926749/10000000000) (-363872967/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2640238303/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2680064059/10000000000) := imul_nn (2640238303/10000000000) (2680064059/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1060383507/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (39814761/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1308615029/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (574480619/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4686747/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp157 rp158 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt234.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt234.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt234.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt234.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-393759513/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-240584459/1250000000) := imul_px (-393759513/2000000000) (-240584459/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2041255571/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1997558521/10000000000) := imul_px (-2041255571/10000000000) (-1997558521/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-454207029/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-16265083/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (575974487/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (437422287/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2180071/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp160 rp161 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt235.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt235.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt235.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt235.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1990656783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2032382041/10000000000) := imul_nn (1990656783/10000000000) (2032382041/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1685164321/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1641327599/10000000000) := imul_px (-1685164321/10000000000) (-1641327599/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (43289709/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1381778721/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-554594917/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-30659321/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2043659/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp163 rp164 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt236.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt236.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt236.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt236.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (214359607/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1757068563/10000000000) := imul_nn (214359607/1250000000) (1757068563/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (106491619/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1746127333/10000000000) := imul_nn (106491619/625000000) (1746127333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2797119581/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (784711821/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (59467607/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (244911077/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1927627/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp166 rp167 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt237.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt237.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt237.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt237.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-76084281/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1174311743/10000000000) := imul_px (-76084281/625000000) (-1174311743/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1956030521/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1993847217/10000000000) := imul_nn (1956030521/10000000000) (1993847217/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (315954217/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1964535541/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2550706591/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (118939661/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3654921/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp169 rp170 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt238.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt238.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt238.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt238.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-540871817/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2135575163/10000000000) := imul_px (-540871817/2500000000) (-2135575163/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-43455299/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-98591601/2500000000) := imul_px (-43455299/1000000000) (-98591601/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-583716183/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-85519811/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2116153601/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2579125121/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1739919/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp172 rp173 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt239.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt239.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt239.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt239.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-558329679/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-518540919/10000000000) := imul_px (-558329679/10000000000) (-518540919/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-405716113/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1999138003/10000000000) := imul_px (-405716113/2000000000) (-1999138003/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-571022931/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-689580541/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21893259/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (289993559/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3325223/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt240.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt240.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt240.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt240.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (42944171/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (706825617/5000000000) := imul_nn (42944171/312500000) (706825617/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-7215381/50000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1403851787/10000000000) := imul_px (-7215381/50000000) (-1403851787/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (23216761/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (724070693/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-338875791/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-823864669/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3187461/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp178 rp179 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt241.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt241.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt241.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt241.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1869890821/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1895635281/10000000000) := imul_nn (1869890821/10000000000) (1895635281/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (60534323/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (13591681/400000000) := imul_nn (60534323/2000000000) (13591681/400000000) hp15 hs15 (by norm_num)
  have hS15 : (2102058431/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1309852987/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1052831549/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-121018161/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (765941/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt133.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt133.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt133.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt133.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (429885457/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (899302137/10000000000) := imul_nn (429885457/5000000000) (899302137/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1594823823/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1628703319/10000000000) := imul_nn (1594823823/10000000000) (1628703319/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (592365869/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3519008111/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (270996137/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (45785227/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2951945/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp184 rp185 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt242.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt242.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt242.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt242.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-622979813/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-584384231/10000000000) := imul_px (-622979813/10000000000) (-584384231/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (82405321/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (83908199/500000000) := imul_nn (82405321/500000000) (83908199/500000000) hp17 hs17 (by norm_num)
  have hS17 : (584712383/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (73365597/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1095049347/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (564558931/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (712565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp187 rp188 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt243.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt243.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt243.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt243.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-314675917/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1542052307/10000000000) := imul_px (-314675917/2000000000) (-1542052307/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (682791803/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (721076413/10000000000) := imul_nn (682791803/10000000000) (721076413/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (765469947/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1392571573/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2872890497/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (885967767/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2757299/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp190 rp191 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt244.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt244.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt244.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt244.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-157648683/1000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-386960651/2500000000) := imul_px (-157648683/1000000000) (-386960651/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-139717711/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-130496699/2500000000) := imul_px (-139717711/2500000000) (-130496699/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-811016883/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-155271031/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2314019653/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (188867767/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (333989/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (337921/2097152) := rpow_mid 20 (by norm_num) rp246 rp247 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt245.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt245.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt245.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt245.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-203827943/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-778148379/10000000000) := imul_px (-203827943/2500000000) (-778148379/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-702981899/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-686846551/5000000000) := imul_px (-702981899/5000000000) (-686846551/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-325265731/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-93341941/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (181611171/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (164819117/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (360970787/10000000000) (635284631/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (1269482481/1000000000) (11526473649/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-203827943/125000000) (-778148379/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-3250439843/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (8125264349/10000000000) := iadd (-3250439843/10000000000) (8125264349/10000000000) (iadd (13055795597/10000000000) (23688231929/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11373580157/5000000000) (-6524706503/5000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-160956169/2500000000) (-14046489/400000000) hM hI20 (by norm_num)
  have f3 := icmul (-702981899/250000000) (-686846551/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (5077863951/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (1571368763/1000000000) := isub (5077863951/10000000000) (1571368763/1000000000) (isub (-22395998089/10000000000) (-1240558833/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (157/256) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (29/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (37615571/1250000000) (318481161/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-19664957517/10000000000) (-1920453811/1000000000) hT hi20 (by norm_num)
  have hY := iadd (-19364032949/10000000000) (-18886056949/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11403616069/10000000000) (-10878689117/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (531232879/10000000000) (549204609/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-5976410339/5000000000) (-2852480499/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2395629883/10000000000) (-1178283691/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391741192341/2000000000) (-1956823368667/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30581741333/10000000000) (31688880921/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (152269893231/10000000000) (159695602847/10000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-2227670969/5000000000) (-4200992711/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (147814551293/10000000000) (19436826267/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1291815883/5000000000) (-594928311/2500000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (268807476337/10000000000) (275386967309/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-11118823963/400000000) (-271187189581/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3404241297/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (18455175033/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9624614119/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (10280075673/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3404241297/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9624614119/10000000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (39/64) (157/256) (28645/2048) (337921/2097152) (3404241297/5000000000) (9624614119/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (157/256) ≤ σ) (h2 : σ ≤ (79/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-99/256) ≤ σ - 1 ∧ σ - 1 ≤ (-49/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5468873/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10967407/16777216) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt228.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt228.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt228.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt228.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1576981739/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-785276049/1250000000) := imul_px (-1576981739/2500000000) (-785276049/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1747284951/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-13688821/80000000) := imul_px (-1747284951/10000000000) (-13688821/80000000) hp2 hs2 (by norm_num)
  have hS2 : (923018261/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (464723951/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1747284951/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-13688821/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8516213/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8552843/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt229.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt229.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt229.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt229.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2401452723/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2384575883/5000000000) := imul_px (-2401452723/5000000000) (-2384575883/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (85087743/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1745753153/10000000000) := imul_nn (85087743/500000000) (1745753153/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-555416201/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-525680079/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-45530091/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1082829/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (891345/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7169485/16777216) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1822424291/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3684958733/10000000000) := imul_nn (1822424291/5000000000) (3684958733/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2152302789/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2198177523/10000000000) := imul_nn (2152302789/10000000000) (2198177523/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (126700809/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (105343943/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1053386349/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2232828051/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3106663/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6252517/16777216) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt231.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt231.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt231.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt231.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1627062733/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3213610241/10000000000) := imul_px (-1627062733/5000000000) (-3213610241/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1852319851/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1805191481/10000000000) := imul_px (-1852319851/10000000000) (-1805191481/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-360054643/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-290005833/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (254452847/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (42763657/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (86751/262144) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5591065/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt232.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt232.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt232.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt232.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (659549191/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (831007959/2500000000) := imul_nn (659549191/2000000000) (831007959/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-278094417/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-118525933/5000000000) := imul_px (-278094417/10000000000) (-118525933/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2577636669/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (274402017/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2364157/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1488943/78125000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2524095/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2543357/8388608) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt233.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt233.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt233.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt233.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-59622137/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-722235093/5000000000) := imul_px (-59622137/400000000) (-722235093/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (81882661/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2659769301/10000000000) := imul_nn (81882661/312500000) (2659769301/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (271770811/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (40610937/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1298301791/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (570070801/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (36319/131072) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (146461/524288) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt234.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt234.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt234.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt234.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-97643501/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1909105367/10000000000) := imul_px (-97643501/500000000) (-1909105367/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1012370921/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1981398607/10000000000) := imul_px (-1012370921/5000000000) (-1981398607/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-108223347/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-609555383/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28593087/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (434477699/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4322879/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4360147/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt235.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt235.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt235.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt235.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (197364407/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1007506423/5000000000) := imul_nn (197364407/1000000000) (1007506423/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1670762527/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3178321/19531250) := imul_px (-1670762527/10000000000) (-3178321/19531250) hp9 hs9 (by norm_num)
  have hS9 : (553928647/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1405457463/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1098900787/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-379172477/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4050719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4087323/16777216) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt236.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt236.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt236.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt236.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (339904273/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (87066779/500000000) := imul_nn (339904273/2000000000) (87066779/500000000) hp10 hc10 (by norm_num)
  have hi10 : (1688609007/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (10815577/62500000) := imul_nn (1688609007/10000000000) (10815577/62500000) hp10 hs10 (by norm_num)
  have hS10 : (2807378659/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3146793043/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29485411/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (486073683/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3819311/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3855259/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt237.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt237.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt237.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt237.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-602999551/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-290840873/2500000000) := imul_px (-602999551/5000000000) (-290840873/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (484448553/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1975258491/10000000000) := imul_nn (484448553/2500000000) (1975258491/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1601379557/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1983429551/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (78984451/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2947405857/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3619615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1827463/8388608) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt238.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt238.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt238.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt238.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1071294273/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-105747291/500000000) := imul_px (-1071294273/5000000000) (-105747291/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-215177661/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-390556883/10000000000) := imul_px (-215177661/5000000000) (-390556883/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-541208989/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-131516269/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (209714711/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1278424487/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1722573/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3479843/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt239.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt239.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt239.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt239.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-69095439/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-256685681/5000000000) := imul_px (-69095439/1250000000) (-256685681/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1004178499/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1979207737/10000000000) := imul_px (-1004178499/5000000000) (-1979207737/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1093972501/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-644887631/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2774691/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (577641237/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (205695/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (831307/4194304) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt240.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt240.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt240.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt240.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (68005987/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1399153213/10000000000) := imul_nn (68005987/500000000) (1399153213/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-285655281/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1389454089/10000000000) := imul_px (-285655281/2000000000) (-1389454089/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (266147239/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (377132791/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1339486293/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-202953213/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (385/2048) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1593733/8388608) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt241.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt241.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt241.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt241.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (925107171/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (117230521/625000000) := imul_nn (925107171/5000000000) (117230521/625000000) hp15 hc15 (by norm_num)
  have hi15 : (37435833/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (168108271/5000000000) := imul_nn (37435833/1250000000) (168108271/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (2116361581/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1314976959/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1039999629/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-47559631/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3030761/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3063769/16777216) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt133.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt133.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt133.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt133.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (53156839/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (44480747/500000000) := imul_nn (53156839/625000000) (44480747/500000000) hp16 hc16 (by norm_num)
  have hi16 : (1577644311/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (805579541/5000000000) := imul_nn (1577644311/10000000000) (805579541/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (593374201/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1759784429/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (268822341/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (283890693/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2919455/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1475975/8388608) := rpow_mid 17 (by norm_num) rp222 rp223 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt242.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt242.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt242.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt242.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-616123239/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-577952321/10000000000) := imul_px (-616123239/10000000000) (-577952321/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (814983431/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1659693949/10000000000) := imul_nn (814983431/5000000000) (1659693949/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1175373883/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2941616537/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (270951443/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2795256721/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (704565/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2850265/16777216) := rpow_mid 18 (by norm_num) rp224 rp225 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt243.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt243.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt243.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt243.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-388928849/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-762369807/5000000000) := imul_px (-388928849/2500000000) (-762369807/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (168781517/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (142596191/2000000000) := imul_nn (168781517/2500000000) (142596191/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (79503237/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1416876923/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (710684403/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (877059419/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2725767/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (344663/2097152) := rpow_mid 19 (by norm_num) rp226 rp227 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt244.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt244.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt244.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt244.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-779229149/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1530141741/10000000000) := imul_px (-779229149/5000000000) (-1530141741/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-276239829/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-129004361/2500000000) := imul_px (-276239829/5000000000) (-129004361/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-95428241/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-56632409/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1145128977/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (374027529/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (10839797/2500000000) (295231121/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (3201832061/1000000000) (41851635033/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-14805353831/5000000000) (-29072693079/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (306371517/1250000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (522966923/400000000) := iadd (306371517/1250000000) (522966923/400000000) (iadd (16030839899/5000000000) (21073433077/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2135579659/2000000000) (-316693519/2000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-289286917/2500000000) (-876739373/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-5248556751/5000000000) (-2451082859/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (1586257/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (402831743/400000000) := isub (1586257/5000000000) (402831743/400000000) (isub (-4900579461/5000000000) (-426319927/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (157/256) ≤ σ ∧ σ ≤ (79/128) := ⟨h1, h2⟩
  have h2s : (29/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (117151477/2000000000) (120537009/2000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1545486309/2000000000) (-7214039769/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-89270927/125000000) (-1652838681/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21797870091/10000000000) (-21391725223/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (197537927/10000000000) (213654243/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-11005762167/5000000000) (-431785263/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-1193389893/5000000000) (-469543457/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244837138951/1250000000) (-195681451857/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1583697319/500000000) (32781600953/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (11976814297/400000000) (152627388343/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1811116769/10000000000) (-326886177/2000000000) hwi hi19 (by norm_num)
  have hZ := iadd (18600577541/625000000) (303620345801/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5108875803/10000000000) (-969312549/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (807800341/80000000) (21642806207/2000000000) hw hi19 (by norm_num)
  have hZI := isub (-56661453419/5000000000) (-10582160537/1000000000) g3 g4 (by norm_num)
  have hPR2 : (1412390637/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (17976678339/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2060154759/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (10306212947/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1412390637/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2060154759/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (157/256) (79/128) (28645/2048) (344663/2097152) (1412390637/2000000000) (2060154759/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (4959121503309465663/512000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (891919/262144) (893169/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6973/2048) (625/262144) (by norm_num) hx2
  have hc2r : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9649412997/10000000000) := cos_encl2 _ (6973/2048) (isub (-9661846049/10000000000) (-9649412997/10000000000) (imul_py (-1931128649/2000000000) (-9655615801/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-1550701/2500000000) (1550701/2500000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644654037/2500000000) := sin_encl2 _ (6973/2048) (iadd (-65616631/250000000) (-644654037/2500000000) (imul_py (-325205549/1250000000) (-650409249/2500000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-1438803/625000000) (1438803/625000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9661846049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9649412997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-65616631/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-644654037/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3149475643/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1251373739/2000000000) := imul_px (-3149475643/5000000000) (-1251373739/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-85556313/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1672025299/10000000000) := imul_px (-85556313/500000000) (-1672025299/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1850524357/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (748626261/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-85556313/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1672025299/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (7860021619269325001/512000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (183035/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (357/128) (251/65536) (by norm_num) hx3
  have hc3r : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9371728573/10000000000) := cos_encl2 _ (357/128) (isub (-9398245051/10000000000) (-9371728573/10000000000) (imul_py (-9385021229/10000000000) (-1876990479/2000000000) pt141.1 hd3.1 (by norm_num)) (imul_px (-6611911/5000000000) (6611911/5000000000) pt141.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1744339433/5000000000) := sin_encl2 _ (357/128) (iadd (3416765103/10000000000) (1744339433/5000000000) (imul_nn (1726354661/5000000000) (3452734647/10000000000) pt141.2 hd3.1 (by norm_num)) (imul_nx (-35944219/10000000000) (35944219/10000000000) pt141.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9398245051/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9371728573/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3416765103/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1744339433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-37270367/78125000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2358244167/5000000000) := imul_px (-37270367/78125000) (-2358244167/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1719547533/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (442718711/2500000000) := imul_nn (1719547533/10000000000) (442718711/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-534779131/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-973357029/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8421273/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (19769909/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (9918243006625585011/512000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (136729/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (539/1024) (1255/262144) (by norm_num) hx4
  have hc4r : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2167607681/2500000000) := cos_encl2 _ (539/1024) (isub (8622227809/10000000000) (2167607681/2500000000) (imul_nn (8646279723/10000000000) (864637881/1000000000) pt144.1 hd4.1 (by norm_num)) (imul_px (-12025957/5000000000) (12025957/5000000000) pt144.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (633168753/1250000000) := sin_encl2 _ (539/1024) (iadd (4982504321/10000000000) (633168753/1250000000) (imul_nn (1004779677/2000000000) (125598899/250000000) pt144.2 hd4.1 (by norm_num)) (imul_px (-2587129/625000000) (2587129/625000000) pt144.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8622227809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2167607681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4982504321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (633168753/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (906299749/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3685164687/10000000000) := imul_nn (906299749/2500000000) (3685164687/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2094884299/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2152909081/10000000000) := imul_nn (2094884299/10000000000) (2152909081/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1277820367/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1355903829/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (525826393/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1125879313/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (23029447089006186603/1024000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816959/1048576) (3828225/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3733/1024) (5633/1048576) (by norm_num) hx5
  have hc5r : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8730922429/10000000000) := cos_encl2 _ (3733/1024) (isub (-8782927483/10000000000) (-8730922429/10000000000) (imul_py (-1094623517/1250000000) (-547303861/625000000) pt147.1 hd5.1 (by norm_num)) (imul_nx (-25939347/10000000000) (25939347/10000000000) pt147.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191258587/400000000) := sin_encl2 _ (3733/1024) (iadd (-2437810131/5000000000) (-191258587/400000000) (imul_py (-2414288653/5000000000) (-4828507631/10000000000) pt147.2 hd5.1 (by norm_num)) (imul_nx (-11760739/2500000000) (11760739/2500000000) pt147.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8782927483/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8730922429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2437810131/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-191258587/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3252699113/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-638607051/2000000000) := imul_px (-3252699113/10000000000) (-638607051/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1805653723/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-218582077/1250000000) := imul_px (-1805653723/10000000000) (-218582077/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-697058379/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-481227597/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (297651849/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (50310201/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (25638286245170874389/1024000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3250515/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12685/2048) (3155/524288) (by norm_num) hx6
  have hc6r : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4982744683/5000000000) := cos_encl2 _ (12685/2048) (isub (2488642801/2500000000) (4982744683/5000000000) (imul_nn (4979970057/5000000000) (1245015057/1250000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-536891/1000000000) (536891/1000000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832235589/10000000000) := sin_encl2 _ (12685/2048) (iadd (-952125479/10000000000) (-832235589/10000000000) (imul_py (-223047153/2500000000) (-111521557/1250000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-59936867/10000000000) (59936867/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2488642801/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4982744683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-952125479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832235589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (812115557/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3297870433/10000000000) := imul_nn (812115557/2500000000) (3297870433/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-315086029/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-271582353/10000000000) := imul_px (-315086029/10000000000) (-271582353/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2551403849/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (704160709/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-871709/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (231519657/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (269793/131072) (271519/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4229/2048) (863/131072) (by norm_num) hx7
  have hc7r : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-585590451/1250000000) := cos_encl2 _ (4229/2048) (isub (-4800757077/10000000000) (-585590451/1250000000) (imul_py (-948558349/2000000000) (-237134447/500000000) pt153.1 hd7.1 (by norm_num)) (imul_px (-14491333/2500000000) (14491333/2500000000) pt153.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4417486181/5000000000) := sin_encl2 _ (4229/2048) (iadd (4386163431/5000000000) (4417486181/5000000000) (imul_nn (4401777099/5000000000) (4401872513/5000000000) pt153.2 hd7.1 (by norm_num)) (imul_nx (-3903417/1250000000) (3903417/1250000000) pt153.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4800757077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-585590451/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4386163431/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4417486181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1444527977/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-10846447/78125000) := imul_px (-1444527977/10000000000) (-10846447/78125000) hp7 hc7 (by norm_num)
  have hi7 : (2599730327/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2658406693/10000000000) := imul_nn (2599730327/10000000000) (2658406693/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (34589871/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (71414881/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2582296147/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (57798527/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2064999/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (2013/512) (3687/524288) (by norm_num) hx8
  have hc8r : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-873497641/1250000000) := cos_encl2 _ (2013/512) (isub (-7088069601/10000000000) (-873497641/1250000000) (imul_py (-3519056191/5000000000) (-7037938347/10000000000) pt156.1 hd8.1 (by norm_num)) (imul_nx (-49957219/10000000000) (49957219/10000000000) pt156.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7054199917/10000000000) := sin_encl2 _ (2013/512) (iadd (-894170643/1250000000) (-7054199917/10000000000) (imul_py (-7103870361/10000000000) (-71036947/100000000) pt156.2 hd8.1 (by norm_num)) (imul_nx (-49494783/10000000000) (49494783/10000000000) pt156.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7088069601/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-873497641/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-894170643/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7054199917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1964049353/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1905110637/10000000000) := imul_px (-1964049353/10000000000) (-1905110637/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-495535561/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-38463273/200000000) := imul_px (-495535561/2500000000) (-38463273/200000000) hp8 hs8 (by norm_num)
  have hS8 : (-857173481/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-476813017/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (600153903/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (9667627/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (7860021619272644689/256000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1460225/262144) (1464063/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (11423/2048) (1919/262144) (by norm_num) hx9
  have hc9r : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119687947/156250000) := cos_encl2 _ (11423/2048) (isub (3782443043/5000000000) (119687947/156250000) (imul_nn (47577221/62500000) (3806279667/5000000000) pt159.1 hd9.1 (by norm_num)) (imul_nx (-23734637/5000000000) (23734637/5000000000) pt159.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6428614673/10000000000) := sin_encl2 _ (11423/2048) (iadd (-1635060611/2500000000) (-6428614673/10000000000) (imul_py (-6484515433/10000000000) (-1621085421/2500000000) pt159.2 hd9.1 (by norm_num)) (imul_px (-55727011/10000000000) (55727011/10000000000) pt159.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782443043/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (119687947/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1635060611/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6428614673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1916022503/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (394742669/2000000000) := imul_nn (1916022503/10000000000) (394742669/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-842592401/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-814114729/5000000000) := imul_px (-842592401/5000000000) (-814114729/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (529424511/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (187112541/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1085030899/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-330733379/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (3294769009563841099/102400000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796333/1048576) (812371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1571/2048) (8019/1048576) (by norm_num) hx10
  have hc10r : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3626205967/5000000000) := cos_encl2 _ (1571/2048) (isub (3573023661/5000000000) (3626205967/5000000000) (imul_nn (1439824873/2000000000) (7199334891/10000000000) pt162.1 hd10.1 (by norm_num)) (imul_px (-53077043/10000000000) (53077043/10000000000) pt162.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6995487633/10000000000) := sin_encl2 _ (1571/2048) (iadd (1721292661/2500000000) (6995487633/10000000000) (imul_nn (6940227661/10000000000) (867553827/1250000000) pt162.2 hd10.1 (by norm_num)) (imul_px (-55057017/10000000000) (55057017/10000000000) pt162.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3573023661/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3626205967/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1721292661/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6995487633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1694593641/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (175103659/1000000000) := imul_nn (1694593641/10000000000) (175103659/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1632730077/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1689004281/10000000000) := imul_nn (1632730077/10000000000) (1689004281/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2753442663/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1623968459/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (273849589/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1027537523/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (17155741729229241553/512000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1096311/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4299/2048) (4233/524288) (by norm_num) hx11
  have hc11r : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485489171/5000000000) := cos_encl2 _ (4299/2048) (isub (-102212039/200000000) (-2485489171/5000000000) (imul_py (-630109037/1250000000) (-1260176999/2500000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-34864827/5000000000) (34864827/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1735445297/2000000000) := sin_encl2 _ (4299/2048) (iadd (4297773467/5000000000) (1735445297/2000000000) (imul_nn (8636245963/10000000000) (269891483/312500000) pt165.2 hd11.1 (by norm_num)) (imul_nx (-40699029/10000000000) (40699029/10000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-102212039/200000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485489171/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4297773467/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1735445297/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-145427911/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-111063447/1000000000) := imul_px (-145427911/1250000000) (-111063447/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (960224533/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (987680851/5000000000) := imul_nn (960224533/5000000000) (987680851/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2544031/16000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (133581403/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (617037061/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (120115969/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1733939/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3395/1024) (4301/524288) (by norm_num) hx12
  have hc12r : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1966952623/2000000000) := cos_encl2 _ (3395/1024) (isub (-1972694513/2000000000) (-1966952623/2000000000) (imul_py (-9849283549/10000000000) (-9848952131/10000000000) pt168.1 hd12.1 (by norm_num)) (imul_nx (-1773627/1250000000) (1773627/1250000000) pt168.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1648771303/10000000000) := sin_encl2 _ (3395/1024) (iadd (-452606707/2500000000) (-1648771303/10000000000) (imul_py (-864814083/5000000000) (-345913993/2000000000) pt168.2 hd12.1 (by norm_num)) (imul_nx (-40399331/5000000000) (40399331/5000000000) pt168.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1972694513/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1966952623/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-452606707/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1648771303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2128006373/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2081015413/10000000000) := imul_px (-2128006373/10000000000) (-2081015413/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-97648161/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-348876577/10000000000) := imul_px (-97648161/2500000000) (-348876577/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-268993499/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (11257407/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5193889/25000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (331752831/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (36701860355903711091/1024000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4640489/1048576) (4658455/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9081/2048) (8983/1048576) (by norm_num) hx13
  have hc13r : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2664808357/10000000000) := cos_encl2 _ (9081/2048) (isub (-2829653581/10000000000) (-2664808357/10000000000) (imul_py (-85852543/312500000) (-1373590281/5000000000) pt171.1 hd13.1 (by norm_num)) (imul_nx (-16474441/2000000000) (16474441/2000000000) pt171.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9591331047/10000000000) := sin_encl2 _ (9081/2048) (iadd (-4819377507/5000000000) (-9591331047/10000000000) (imul_py (-9615219449/10000000000) (-2403716653/2500000000) pt171.2 hd13.1 (by norm_num)) (imul_nx (-4707113/2000000000) (4707113/2000000000) pt171.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2829653581/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2664808357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4819377507/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9591331047/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-581060879/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-536353401/10000000000) := imul_px (-581060879/10000000000) (-536353401/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1979289441/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-965236959/5000000000) := imul_px (-1979289441/10000000000) (-965236959/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1119047877/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-240033183/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98266159/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (72354873/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (472028391618141311/12800000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5745297/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11203/2048) (9361/1048576) (by norm_num) hx14
  have hc14r : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (867285179/1250000000) := cos_encl2 _ (11203/2048) (isub (6808323183/10000000000) (867285179/1250000000) (imul_nn (3436582679/5000000000) (6873439257/10000000000) pt174.1 hd14.1 (by norm_num)) (imul_nx (-2593687/400000000) (2593687/400000000) pt174.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7201670057/10000000000) := sin_encl2 _ (11203/2048) (iadd (-58597461/80000000) (-7201670057/10000000000) (imul_py (-7263321059/10000000000) (-7263031623/10000000000) pt174.2 hd14.1 (by norm_num)) (imul_px (-30680783/5000000000) (30680783/5000000000) pt174.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323183/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (867285179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-58597461/80000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7201670057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1308307337/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1361057251/10000000000) := imul_nn (1308307337/10000000000) (1361057251/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1436856157/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-55355761/400000000) := imul_px (-1436856157/10000000000) (-55355761/400000000) hp14 hs14 (by norm_num)
  have hS14 : (9462973/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (176198177/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-669294999/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-132069059/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (148595/1048576) (167821/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (309/2048) (9613/1048576) (by norm_num) hx15
  have hc15r : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950086601/5000000000) := cos_encl2 _ (309/2048) (isub (493609921/500000000) (4950086601/5000000000) (imul_nn (4942989041/5000000000) (494319677/500000000) pt177.1 hd15.1 (by norm_num)) (imul_px (-6889831/5000000000) (6889831/5000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (398426581/2500000000) := sin_encl2 _ (309/2048) (iadd (1412372747/10000000000) (398426581/2500000000) (imul_nn (1503007953/10000000000) (751535559/5000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-45317603/5000000000) (45317603/5000000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (493609921/500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4950086601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1412372747/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (398426581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (454251649/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (372223899/2000000000) := imul_nn (454251649/2500000000) (372223899/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (129975639/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (74899647/2500000000) := imul_nn (129975639/5000000000) (74899647/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (250783257/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (137105519/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1685373/15625000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-360746707/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (19836486013257795089/512000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1114033/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2157/2048) (9649/1048576) (by norm_num) hx16
  have hc16r : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1256924519/2500000000) := cos_encl2 _ (2157/2048) (isub (973510737/2000000000) (1256924519/2500000000) (imul_nn (247376057/500000000) (4947730621/10000000000) pt180.1 hd16.1 (by norm_num)) (imul_px (-15993491/2000000000) (15993491/2000000000) pt180.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (349430049/400000000) := sin_encl2 _ (2157/2048) (iadd (8644325223/10000000000) (349430049/400000000) (imul_nn (4344927129/5000000000) (869022219/1000000000) pt180.2 hd16.1 (by norm_num)) (imul_px (-9105807/2000000000) (9105807/2000000000) pt180.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (973510737/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1256924519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8644325223/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (349430049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (430234621/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (908242249/10000000000) := imul_nn (430234621/5000000000) (908242249/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (764056901/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (394523409/2500000000) := imul_nn (764056901/5000000000) (394523409/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1433367649/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3650352629/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (224737541/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1217346929/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (10135112435021736071/256000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1982779/1048576) (2002629/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (973/512) (9925/1048576) (by norm_num) hx17
  have hc17r : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3146889519/10000000000) := cos_encl2 _ (973/512) (isub (-332614931/1000000000) (-3146889519/10000000000) (imul_py (-3236591907/10000000000) (-1618223461/5000000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-89557403/10000000000) (89557403/10000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9492372353/10000000000) := sin_encl2 _ (973/512) (iadd (9430678417/10000000000) (9492372353/10000000000) (imul_nn (1182664183/1250000000) (4730868653/5000000000) pt183.2 hd17.1 (by norm_num)) (imul_nx (-30635047/10000000000) (30635047/10000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-332614931/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3146889519/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9430678417/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9492372353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-72349309/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-267806191/5000000000) := imul_px (-72349309/1250000000) (-267806191/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1605136787/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (825899881/5000000000) := imul_nn (1605136787/10000000000) (825899881/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1143970413/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3114740247/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2054611869/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2869146691/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (5169791185465345027/128000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (705035/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (691/256) (2549/262144) (by norm_num) hx18
  have hc18r : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2248831717/2500000000) := cos_encl2 _ (691/256) (isub (-2269751351/2500000000) (-2248831717/2500000000) (imul_py (-9037379757/10000000000) (-1807390503/2000000000) pt186.1 hd18.1 (by norm_num)) (imul_px (-41625647/10000000000) (41625647/10000000000) pt186.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4368737/10000000) := sin_encl2 _ (691/256) (iadd (262048859/625000000) (4368737/10000000) (imul_nn (4280658183/10000000000) (4280860561/10000000000) pt186.2 hd18.1 (by norm_num)) (imul_nx (-87876439/10000000000) (87876439/10000000000) pt186.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269751351/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2248831717/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (262048859/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4368737/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1525106619/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1477308867/10000000000) := imul_px (-1525106619/10000000000) (-1477308867/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (344291749/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (3669339/50000000) := imul_nn (344291749/5000000000) (3669339/50000000) hp18 hs18 (by norm_num)
  have hS18 : (762834207/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (81871569/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2743195367/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3603014491/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806351/524288) (1816561/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1769/512) (5105/524288) (by norm_num) hx19
  have hc19r : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-592635473/625000000) := cos_encl2 _ (1769/512) (isub (-954267177/1000000000) (-592635473/625000000) (imul_py (-4756322571/5000000000) (-2378048549/2500000000) pt189.1 hd19.1 (by norm_num)) (imul_nx (-7506657/2500000000) (7506657/2500000000) pt189.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990990129/10000000000) := sin_encl2 _ (1769/512) (iadd (-3176385849/10000000000) (-2990990129/10000000000) (imul_py (-1541880541/5000000000) (-192725931/625000000) pt189.2 hd19.1 (by norm_num)) (imul_nx (-92624767/10000000000) (92624767/10000000000) pt189.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-954267177/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-592635473/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3176385849/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990990129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-193798151/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-75275951/500000000) := imul_px (-193798151/1250000000) (-75275951/500000000) hp19 hc19 (by norm_num)
  have hi19 : (-516063191/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-47489063/1000000000) := imul_px (-516063191/10000000000) (-47489063/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-787551001/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (3297809/250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (139195761/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3128123861/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp285 rp286 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4364009/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (267/64) (10519/1048576) (by norm_num) hx20
  have hc20r : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-202379701/400000000) := cos_encl2 _ (267/64) (isub (-1046356787/2000000000) (-202379701/400000000) (imul_py (-1286441923/2500000000) (-160797149/312500000) pt284.1 hd20.1 (by norm_num)) (imul_nx (-86016243/10000000000) (86016243/10000000000) pt284.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4261195439/5000000000) := sin_encl2 _ (267/64) (iadd (-4313031961/5000000000) (-4261195439/5000000000) (imul_py (-8574443123/10000000000) (-8574011677/10000000000) pt284.2 hd20.1 (by norm_num)) (imul_nx (-51620799/10000000000) (51620799/10000000000) pt284.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1046356787/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-202379701/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4313031961/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4261195439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-823513727/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-777969967/10000000000) := imul_px (-823513727/10000000000) (-777969967/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1357793467/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1310440547/10000000000) := imul_px (-1357793467/10000000000) (-1310440547/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-201383091/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-646057607/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (869338709/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (908841657/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2562495/16777216) := rpow_mid 21 (by norm_num) rp288 rp289 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (43564071561370980629/1024000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5100363/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9941/2048) (10571/1048576) (by norm_num) hx21
  have hc21r : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (302244857/2000000000) := cos_encl2 _ (9941/2048) (isub (65577257/500000000) (302244857/2000000000) (imul_nn (28226977/200000000) (56456823/400000000) pt287.1 hd21.1 (by norm_num)) (imul_nx (-9980371/1000000000) (9980371/1000000000) pt287.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4942580757/5000000000) := sin_encl2 _ (9941/2048) (iadd (-396564899/400000000) (-4942580757/5000000000) (imul_py (-9899893533/10000000000) (-1237423807/1250000000) pt287.2 hd21.1 (by norm_num)) (imul_px (-7114471/5000000000) (7114471/5000000000) pt287.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (65577257/500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (302244857/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-396564899/400000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4942580757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (195612129/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (115409633/5000000000) := imul_nn (195612129/10000000000) (115409633/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1514249401/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-737167723/5000000000) := imul_px (-1514249401/10000000000) (-737167723/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1415452599/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-415238341/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-161227673/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (85836967/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1215277/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (155623/1048576) := rpow_mid 22 (by norm_num) rp291 rp292 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760851/1048576) (5782701/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11273/2048) (10925/1048576) (by norm_num) hx22
  have hc22r : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1797704677/2500000000) := cos_encl2 _ (11273/2048) (isub (7044063779/10000000000) (1797704677/2500000000) (imul_nn (3558624041/5000000000) (1423526881/2000000000) pt290.1 hd22.1 (by norm_num)) (imul_nx (-73184303/10000000000) (73184303/10000000000) pt290.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-34748267/50000000) := sin_encl2 _ (11273/2048) (iadd (-7098350379/10000000000) (-34748267/50000000) (imul_py (-1404838503/2000000000) (-109747051/156250000) pt290.2 hd22.1 (by norm_num)) (imul_px (-9269733/1250000000) (9269733/1250000000) pt290.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7044063779/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1797704677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098350379/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-34748267/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (40819591/400000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (106721571/1000000000) := imul_nn (40819591/400000000) (106721571/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1053492147/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-503406163/5000000000) := imul_px (-1053492147/10000000000) (-503406163/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-49370353/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (651977369/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1698402839/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-331732229/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2363957/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2422585/16777216) := rpow_mid 23 (by norm_num) rp294 rp295 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (22432893367858349827/512000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6412177/1048576) (6433903/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12545/2048) (10863/1048576) (by norm_num) hx23
  have hc23r : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (61826157/62500000) := cos_encl2 _ (12545/2048) (isub (985911633/1000000000) (61826157/62500000) (imul_nn (4937692871/5000000000) (2468978927/2500000000) pt293.1 hd23.1 (by norm_num)) (imul_nx (-4067353/2500000000) (4067353/2500000000) pt293.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-734022921/5000000000) := sin_encl2 _ (12545/2048) (iadd (-1672754431/10000000000) (-734022921/5000000000) (imul_py (-785221137/5000000000) (-1570357999/10000000000) pt293.2 hd23.1 (by norm_num)) (imul_px (-102312157/10000000000) (102312157/10000000000) pt293.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (985911633/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (61826157/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1672754431/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-734022921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (694588633/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (285681001/2000000000) := imul_nn (694588633/5000000000) (285681001/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-48308251/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-103425897/5000000000) := imul_px (-48308251/2000000000) (-103425897/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (497107221/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1040191187/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-969972047/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-217579063/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-398198189/5000000000) (-74566083/2000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-6780213541/2500000000) (-1520184967/1250000000) hT hI23 (by norm_num)
  have e3 := icmul (15975538559/5000000000) (6570663023/2000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (252114161/625000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (5079751241/2500000000) := iadd (252114161/625000000) (5079751241/2500000000) (iadd (-13958625271/5000000000) (-12534310151/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13892787549/10000000000) (14542106431/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (163184297/5000000000) (742634849/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1111089773/2000000000) (-2378795631/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (8953871981/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (34313293133/10000000000) := isub (8953871981/5000000000) (34313293133/10000000000) (isub (131501527/100000000) (7189461067/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-546811291/10000000000) (-260470737/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1688400499/5000000000) (-578094203/2000000000) hT hi23 (by norm_num)
  have hY := iadd (-3923612289/10000000000) (-3411412489/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9705926513/5000000000) (4992355701/2500000000) hT hr23 (by norm_num)
  have v2 := imul_nx (38784711/5000000000) (23116253/2500000000) hM hi23 (by norm_num)
  have hYI := isub (9659694007/5000000000) (9945926691/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956859379411/10000000000) (-195493859291/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2046918869/625000000) (8737640381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-69879693291/2500000000) (-271575624969/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-3376801/40000000) (-10585221/156250000) hwi hi23 (by norm_num)
  have hZ := iadd (-140181486707/5000000000) (-272253079113/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4549653053/10000000000) (4992355701/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (4043825551/1000000000) (47266227037/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-1334892937/312500000) (-35445899809/10000000000) g3 g4 (by norm_num)
  have hPR2 : (944744989/2000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (2129438691/1000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (312281883/400000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (24525171953/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (944744989/2000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (312281883/400000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (79/128) (5/8) (57263/4096) (2422585/16777216) (944744989/2000000000) (312281883/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (79/128) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-49/128) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10937751/16777216) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (19845843500175409341/2048000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3572673/1048576) (3577919/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6983/2048) (2623/1048576) (by norm_num) hx2
  have hc2r : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9636168837/10000000000) := cos_encl2 _ (6983/2048) (isub (-964945069/1000000000) (-9636168837/10000000000) (imul_py (-9642824849/10000000000) (-4821397339/5000000000) pt228.1 hd2.1 (by norm_num)) (imul_nx (-6625841/10000000000) (6625841/10000000000) pt228.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-656157547/2500000000) := sin_encl2 _ (6983/2048) (iadd (-534576259/2000000000) (-656157547/2500000000) (imul_py (-1324379943/5000000000) (-2648751597/10000000000) pt228.2 hd2.1 (by norm_num)) (imul_nx (-24121409/10000000000) (24121409/10000000000) pt228.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-964945069/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9636168837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-534576259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-656157547/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3145435123/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3124140461/5000000000) := imul_px (-3145435123/5000000000) (-3124140461/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1742560271/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-340372341/2000000000) := imul_px (-1742560271/10000000000) (-340372341/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1854564877/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1875859539/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1742560271/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-340372341/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4258109/8388608) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (31454917742974306907/2048000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (365963/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2863/1024) (501/131072) (by norm_num) hx3
  have hc3r : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9395383761/10000000000) := cos_encl2 _ (2863/1024) (isub (-4710678197/5000000000) (-9395383761/10000000000) (imul_py (-9408404443/10000000000) (-294010491/312500000) pt229.1 hd3.1 (by norm_num)) (imul_px (-12951951/10000000000) (12951951/10000000000) pt229.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3424461051/10000000000) := sin_encl2 _ (2863/1024) (iadd (209532019/625000000) (3424461051/10000000000) (imul_nn (33884743/100000000) (677699811/2000000000) pt229.2 hd3.1 (by norm_num)) (imul_nx (-8990499/2500000000) (8990499/2500000000) pt229.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4710678197/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9395383761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (209532019/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3424461051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-956467687/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4728393227/10000000000) := imul_px (-956467687/2000000000) (-4728393227/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (843605587/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (869138743/5000000000) := imul_nn (843605587/5000000000) (869138743/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1073208681/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-976674149/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-55349097/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (36415781/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7130765/16777216) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (39691687000377445977/2048000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278395/524288) (283269/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1097/2048) (2437/524288) (by norm_num) hx4
  have hc4r : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4311561333/5000000000) := cos_encl2 _ (1097/2048) (isub (4287790639/5000000000) (4311561333/5000000000) (imul_nn (4299652761/5000000000) (4299699211/5000000000) pt230.1 hd4.1 (by norm_num)) (imul_px (-5931061/2500000000) (5931061/2500000000) pt230.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2571962917/5000000000) := sin_encl2 _ (1097/2048) (iadd (5063927099/10000000000) (2571962917/5000000000) (imul_nn (5103898897/10000000000) (1275988509/2500000000) pt230.2 hd4.1 (by norm_num)) (imul_px (-19985899/5000000000) (19985899/5000000000) pt230.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4287790639/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4311561333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5063927099/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2571962917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (450698319/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3665057499/10000000000) := imul_nn (450698319/1250000000) (3665057499/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2129118349/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2186305899/10000000000) := imul_nn (2129118349/10000000000) (2186305899/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2532377871/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (53767667/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (518442313/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (27784021/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6213331/16777216) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (92161243179660441921/4096000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (957021/262144) (959907/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (117/32) (1443/262144) (by norm_num) hx5
  have hc5r : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1084673353/1250000000) := cos_encl2 _ (117/32) (isub (-4365855049/5000000000) (-1084673353/1250000000) (imul_py (-8704614401/10000000000) (-8704482521/10000000000) pt231.1 hd5.1 (by norm_num)) (imul_nx (-27095697/10000000000) (27095697/10000000000) pt231.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218594011/2500000000) := sin_encl2 _ (117/32) (iadd (-994056321/2000000000) (-1218594011/2500000000) (imul_py (-4922366113/10000000000) (-307643221/625000000) pt231.2 hd5.1 (by norm_num)) (imul_nx (-11978873/2500000000) (11978873/2500000000) pt231.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4365855049/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1084673353/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-994056321/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218594011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1616865547/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-793364111/2500000000) := imul_px (-1616865547/5000000000) (-793364111/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-73628437/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1782635761/10000000000) := imul_px (-73628437/400000000) (-1782635761/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-701353223/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-242536547/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (233058327/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (440085919/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5552069/16777216) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (102601522486352629823/4096000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6513221/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12709/2048) (6213/1048576) (by norm_num) hx6
  have hc6r : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987243047/5000000000) := cos_encl2 _ (12709/2048) (isub (4982561099/5000000000) (4987243047/5000000000) (imul_nn (62310729/62500000) (2492472913/2500000000) pt232.1 hd6.1 (by norm_num)) (imul_nx (-2297221/5000000000) (2297221/5000000000) pt232.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35816143/500000000) := sin_encl2 _ (12709/2048) (iadd (-834483249/10000000000) (-35816143/500000000) (imul_py (-775409861/10000000000) (-96924531/1250000000) pt232.2 hd6.1 (by norm_num)) (imul_px (-14768347/2500000000) (14768347/2500000000) pt232.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561099/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987243047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-834483249/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-35816143/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (81297633/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (103151491/312500000) := imul_nn (81297633/250000000) (103151491/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-276154791/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-233756703/10000000000) := imul_px (-276154791/10000000000) (-233756703/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2550552097/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1407887309/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-2693529/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1611947/78125000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5048195/16777216) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (111428652865300904677/4096000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1086071/524288) (1093001/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (133/64) (3465/524288) (by norm_num) hx7
  have hc7r : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1200142443/2500000000) := cos_encl2 _ (133/64) (isub (-1229051641/2500000000) (-1200142443/2500000000) (imul_py (-4858441221/10000000000) (-971667023/2000000000) pt233.1 hd7.1 (by norm_num)) (imul_px (-57765343/10000000000) (57765343/10000000000) pt233.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772563991/10000000000) := sin_encl2 _ (133/64) (iadd (8708154587/10000000000) (8772563991/10000000000) (imul_nn (4370131923/5000000000) (2185113683/2500000000) pt233.2 hd7.1 (by norm_num)) (imul_nx (-32109259/10000000000) (32109259/10000000000) pt233.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1229051641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1200142443/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8708154587/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772563991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1183413/8000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-177834613/1250000000) := imul_px (-1183413/8000000) (-177834613/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1290356249/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (164976767/625000000) := imul_nn (1290356249/5000000000) (164976767/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1071285847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (696548857/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1268808017/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (177872343/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4648837/16777216) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (119075061001158907963/4096000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4144297/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (505/128) (7337/1048576) (by norm_num) hx8
  have hc8r : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1722447333/2500000000) := cos_encl2 _ (505/128) (isub (-1398141917/2000000000) (-1722447333/2500000000) (imul_py (-867541801/1250000000) (-6940164509/10000000000) pt234.1 hd8.1 (by norm_num)) (imul_nx (-50375177/10000000000) (50375177/10000000000) pt234.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7150689123/10000000000) := sin_encl2 _ (505/128) (iadd (-7247989911/10000000000) (-7150689123/10000000000) (imul_py (-3599713819/5000000000) (-1799812849/2500000000) pt234.2 hd8.1 (by norm_num)) (imul_nx (-48562273/10000000000) (48562273/10000000000) pt234.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1398141917/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1722447333/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247989911/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7150689123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-484267911/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-939170463/5000000000) := imul_px (-484267911/2500000000) (-939170463/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-502090509/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-194946919/1000000000) := imul_px (-502090509/2500000000) (-194946919/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-865785797/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-121310803/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (264626999/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (448244149/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1080721/4194304) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (31454917742987591923/1024000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5856243/1048576) (5871629/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11453/2048) (7693/1048576) (by norm_num) hx9
  have hc9r : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876739219/5000000000) := cos_encl2 _ (11453/2048) (isub (1914942153/2500000000) (3876739219/5000000000) (imul_nn (7706519819/10000000000) (7706727231/10000000000) pt235.1 hd9.1 (by norm_num)) (imul_nx (-46751207/10000000000) (46751207/10000000000) pt235.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6315598819/10000000000) := sin_encl2 _ (11453/2048) (iadd (-1607213231/2500000000) (-6315598819/10000000000) (imul_py (-6372311621/10000000000) (-3186070061/5000000000) pt235.2 hd9.1 (by norm_num)) (imul_px (-56541303/10000000000) (56541303/10000000000) pt235.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1914942153/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3876739219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1607213231/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6315598819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (9700271/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1997791999/10000000000) := imul_nn (9700271/50000000) (1997791999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1656483737/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-79980249/500000000) := imul_px (-1656483737/10000000000) (-79980249/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1074268403/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1512548787/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1127229739/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-351558341/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1012681/4194304) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (13185293018006445793/409600000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (406081/524288) (414143/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (801/1024) (4031/524288) (by norm_num) hx10
  have hc10r : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7147652179/10000000000) := cos_encl2 _ (801/1024) (isub (439940987/625000000) (7147652179/10000000000) (imul_nn (1418649831/2000000000) (55417647/78125000) pt236.1 hd10.1 (by norm_num)) (imul_px (-54193363/10000000000) (54193363/10000000000) pt236.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3551571949/5000000000) := sin_encl2 _ (801/1024) (iadd (6993859129/10000000000) (3551571949/5000000000) (imul_nn (3524198673/5000000000) (7048605681/10000000000) pt236.2 hd10.1 (by norm_num)) (imul_px (-54538217/10000000000) (54538217/10000000000) pt236.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (439940987/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7147652179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6993859129/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3551571949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (166922197/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (431435797/2500000000) := imul_nn (166922197/1000000000) (431435797/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (10365651/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (857498511/5000000000) := imul_nn (10365651/62500000) (857498511/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2743490373/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (129531679/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (531274421/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (50594017/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (954829/4194304) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (68655338503099731571/2048000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2226425/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1083/512) (8441/1048576) (by norm_num) hx11
  have hc11r : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2555172989/5000000000) := cos_encl2 _ (1083/512) (isub (-1312058893/2500000000) (-2555172989/5000000000) (imul_py (-1294843671/2500000000) (-2589603433/5000000000) pt237.1 hd11.1 (by norm_num)) (imul_px (-8607611/1250000000) (8607611/1250000000) pt237.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595878603/10000000000) := sin_encl2 _ (1083/512) (iadd (2128053467/2500000000) (8595878603/10000000000) (imul_nn (8553907653/10000000000) (4277092409/5000000000) pt237.2 hd11.1 (by norm_num)) (imul_nx (-8338757/2000000000) (8338757/2000000000) pt237.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1312058893/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2555172989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2128053467/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595878603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1194755441/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-228354501/2000000000) := imul_px (-1194755441/10000000000) (-228354501/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (950915241/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1956842941/10000000000) := imul_nn (950915241/5000000000) (1956842941/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (387183733/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (209651947/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2433104903/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2968723281/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (904905/4194304) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (142293209486756588569/4096000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3485071/1048576) (3502705/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (853/256) (8817/1048576) (by norm_num) hx12
  have hc12r : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9802949447/10000000000) := cos_encl2 _ (853/256) (isub (-4917564791/5000000000) (-9802949447/10000000000) (imul_py (-9819213079/10000000000) (-196377319/200000000) pt238.1 hd12.1 (by norm_num)) (imul_nx (-15916503/10000000000) (15916503/10000000000) pt238.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-72410543/400000000) := sin_encl2 _ (853/256) (iadd (-987730557/5000000000) (-72410543/400000000) (imul_py (-473223951/2500000000) (-378565777/2000000000) pt238.2 hd12.1 (by norm_num)) (imul_nx (-8256531/1000000000) (8256531/1000000000) pt238.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4917564791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9802949447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-987730557/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-72410543/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2121891483/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2074283707/10000000000) := imul_px (-2121891483/10000000000) (-2074283707/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-426198159/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-191524003/5000000000) := imul_px (-426198159/10000000000) (-191524003/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-573156551/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (22235763/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (250863343/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (103427011/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3445151/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (146876695056266280537/4096000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658443/1048576) (4676341/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2279/512) (8949/1048576) (by norm_num) hx13
  have hc13r : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2500022417/10000000000) := cos_encl2 _ (2279/512) (isub (-2665014723/10000000000) (-2500022417/10000000000) (imul_py (-2582565597/10000000000) (-2582471543/10000000000) pt239.1 hd13.1 (by norm_num)) (imul_nx (-41224563/5000000000) (41224563/5000000000) pt239.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2409592781/2500000000) := sin_encl2 _ (2279/512) (iadd (-4841402207/5000000000) (-2409592781/2500000000) (imul_py (-2415190921/2500000000) (-4830205927/5000000000) pt239.2 hd13.1 (by norm_num)) (imul_nx (-2204073/1000000000) (2204073/1000000000) pt239.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2665014723/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2500022417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4841402207/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2409592781/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-547252783/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-125796619/2500000000) := imul_px (-547252783/10000000000) (-125796619/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-994167427/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-387988361/2000000000) := imul_px (-994167427/5000000000) (-387988361/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-560204667/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-480950713/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1857189/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (64573347/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3291125/16777216) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (1889004248321310077/51200000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5744643/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5619/1024) (9213/1048576) (by norm_num) hx14
  have hc14r : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7059334177/10000000000) := cos_encl2 _ (5619/1024) (isub (693351281/1000000000) (7059334177/10000000000) (imul_nn (437268029/625000000) (6996558523/10000000000) pt240.1 hd14.1 (by norm_num)) (imul_nx (-31387827/5000000000) (31387827/5000000000) pt240.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7083051173/10000000000) := sin_encl2 _ (5619/1024) (iadd (-72062733/100000000) (-7083051173/10000000000) (imul_py (-7144800127/10000000000) (-3572262173/5000000000) pt240.2 hd14.1 (by norm_num)) (imul_px (-61473173/10000000000) (61473173/10000000000) pt240.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (693351281/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7059334177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-72062733/100000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7083051173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1332364143/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (346200931/2500000000) := imul_nn (1332364143/10000000000) (346200931/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-706814117/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1361099873/10000000000) := imul_px (-706814117/5000000000) (-1361099873/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (211954809/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (903853011/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-174382043/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-715366403/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3153925/16777216) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (155071078665662081273/4096000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167765/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (173/1024) (9387/1048576) (by norm_num) hx15
  have hc15r : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9872678911/10000000000) := cos_encl2 _ (173/1024) (isub (4921089577/5000000000) (9872678911/10000000000) (imul_nn (2464307883/2500000000) (9857626533/10000000000) pt241.1 hd15.1 (by norm_num)) (imul_px (-7526189/5000000000) (7526189/5000000000) pt241.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (884837287/5000000000) := sin_encl2 _ (173/1024) (iadd (63724539/400000000) (884837287/5000000000) (imul_nn (105085021/625000000) (1681427713/10000000000) pt241.2 hd15.1 (by norm_num)) (imul_px (-88246861/10000000000) (88246861/10000000000) pt241.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4921089577/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9872678911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (63724539/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (884837287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1811481463/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1855950883/10000000000) := imul_nn (1811481463/10000000000) (1855950883/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (29321713/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (332678609/10000000000) := imul_nn (29321713/1000000000) (332678609/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (126464767/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1379901947/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-550919607/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-191343897/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1515383/8388608) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (79383374000781404723/2048000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (278395/262144) (283269/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1097/1024) (2437/262144) (by norm_num) hx16
  have hc16r : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (487153633/1000000000) := cos_encl2 _ (1097/1024) (isub (1177029493/2500000000) (487153633/1000000000) (imul_nn (239486183/500000000) (2394965321/5000000000) pt133.1 hd16.1 (by norm_num)) (imul_px (-10200711/1250000000) (10200711/1250000000) pt133.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8822716049/10000000000) := sin_encl2 _ (1097/1024) (iadd (8733278339/10000000000) (8822716049/10000000000) (imul_nn (8777807533/10000000000) (1755637371/2000000000) pt133.2 hd16.1 (by norm_num)) (imul_px (-22264597/5000000000) (22264597/5000000000) pt133.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1177029493/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (487153633/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8733278339/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8822716049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (3329139/40000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (55001999/625000000) := imul_nn (3329139/40000000) (55001999/625000000) hp16 hc16 (by norm_num)
  have hi16 : (12350709/80000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (796901817/5000000000) := imul_nn (12350709/80000000) (796901817/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1427860511/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1819917939/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (441999411/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3784737/31250000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (729865/4194304) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (40559573930159317397/1024000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (500527/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1965/1024) (2513/262144) (by norm_num) hx17
  have hc17r : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3321315429/10000000000) := cos_encl2 _ (1965/1024) (isub (-3501696387/10000000000) (-3321315429/10000000000) (imul_py (-106612009/312500000) (-426428441/1250000000) pt242.1 hd17.1 (by norm_num)) (imul_px (-90112099/10000000000) (90112099/10000000000) pt242.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2358190677/2500000000) := sin_encl2 _ (1965/1024) (iadd (1170865201/1250000000) (2358190677/2500000000) (imul_nn (2349906549/2500000000) (235001453/250000000) pt242.2 hd17.1 (by norm_num)) (imul_nx (-8176147/2500000000) (8176147/2500000000) pt242.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501696387/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3321315429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1170865201/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2358190677/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-609342011/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-22612013/400000000) := imul_px (-609342011/10000000000) (-22612013/400000000) hp17 hc17 (by norm_num)
  have hi17 : (79714257/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1641426887/10000000000) := imul_nn (79714257/500000000) (1641426887/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2246379011/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3074535553/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2036284551/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2852542727/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2818265/16777216) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (20688919746544276489/512000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840097/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5567/2048) (10207/1048576) (by norm_num) hx18
  have hc18r : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9076836723/10000000000) := cos_encl2 _ (5567/2048) (isub (-1144655551/1250000000) (-9076836723/10000000000) (imul_py (-455862827/500000000) (-9116824591/10000000000) pt243.1 hd18.1 (by norm_num)) (imul_px (-9996967/2500000000) (9996967/2500000000) pt243.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4196745029/10000000000) := sin_encl2 _ (5567/2048) (iadd (4019052849/10000000000) (4196745029/10000000000) (imul_nn (2053900813/5000000000) (1026999063/2500000000) pt243.2 hd18.1 (by norm_num)) (imul_nx (-88748777/10000000000) (88748777/10000000000) pt243.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1144655551/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9076836723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019052849/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4196745029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1538249339/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1490695287/10000000000) := imul_px (-1538249339/10000000000) (-1490695287/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (16501297/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (704976299/10000000000) := imul_nn (16501297/250000000) (704976299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (88516209/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (791920133/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2696336431/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1778759513/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (681443/4194304) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (168607409263953969237/4096000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (913419/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (1779/512) (2571/262144) (by norm_num) hx19
  have hc19r : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883617969/2000000000) := cos_encl2 _ (1779/512) (isub (-9482665487/10000000000) (-1883617969/2000000000) (imul_py (-9450604927/10000000000) (-1890030081/2000000000) pt244.1 hd19.1 (by norm_num)) (imul_nx (-400757/125000000) (400757/125000000) pt244.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3176110111/10000000000) := sin_encl2 _ (1779/512) (iadd (-672328517/2000000000) (-3176110111/10000000000) (imul_py (-1634477479/5000000000) (-1634398869/5000000000) pt244.2 hd19.1 (by norm_num)) (imul_nx (-92687627/10000000000) (92687627/10000000000) pt244.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9482665487/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1883617969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-672328517/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3176110111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1540636067/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-747672581/5000000000) := imul_px (-1540636067/10000000000) (-747672581/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-273080803/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-252141409/5000000000) := imul_px (-273080803/5000000000) (-252141409/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-166501279/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (86421/9765625) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (86006993/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (190827263/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2579739/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (2640833/16777216) := rpow_mid 20 (by norm_num) rp285 rp286 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (171544617180468244887/4096000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4406007/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8585/2048) (10487/1048576) (by norm_num) hx20
  have hc20r : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443037691/5000000000) := cos_encl2 _ (8585/2048) (isub (-1011971859/2000000000) (-2443037691/5000000000) (imul_py (-310818231/625000000) (-4972842981/10000000000) pt245.1 hd20.1 (by norm_num)) (imul_nx (-86767599/10000000000) (86767599/10000000000) pt245.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2156390807/2500000000) := sin_encl2 _ (8585/2048) (iadd (-1745094143/2000000000) (-2156390807/2500000000) (imul_py (-8675733917/10000000000) (-4337650013/5000000000) pt245.2 hd20.1 (by norm_num)) (imul_nx (-24868399/5000000000) (24868399/5000000000) pt245.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1011971859/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443037691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1745094143/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2156390807/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-199112943/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-751304579/10000000000) := imul_px (-199112943/2500000000) (-751304579/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-343360171/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-82894049/625000000) := imul_px (-343360171/2500000000) (-82894049/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-1628958167/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-26512379/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (776734141/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (53966607/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (625565/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2562495/16777216) := rpow_mid 21 (by norm_num) rp288 rp289 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (174338488351302429503/4096000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2550123/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4991/1024) (5269/524288) (by norm_num) hx21
  have hc21r : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1708504001/10000000000) := cos_encl2 _ (4991/1024) (isub (377511551/2500000000) (1708504001/10000000000) (imul_nn (1609234467/10000000000) (804657869/5000000000) pt296.1 hd21.1 (by norm_num)) (imul_nx (-99188263/10000000000) (99188263/10000000000) pt296.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852983913/10000000000) := sin_encl2 _ (4991/1024) (iadd (-1977165799/2000000000) (-9852983913/10000000000) (imul_py (-9869655661/10000000000) (-9869157247/10000000000) pt296.2 hd21.1 (by norm_num)) (imul_px (-8086667/5000000000) (8086667/5000000000) pt296.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (377511551/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1708504001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1977165799/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852983913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (225217831/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (2609511/100000000) := imul_nn (225217831/10000000000) (2609511/100000000) hp21 hc21 (by norm_num)
  have hi21 : (-1509927951/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-367384069/2500000000) := imul_px (-1509927951/10000000000) (-367384069/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-87733771/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-3214867/80000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-73319381/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (64348787/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1215277/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (155623/1048576) := rpow_mid 22 (by norm_num) rp291 rp292 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (177002364006603250099/4096000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5781941/1048576) (5803595/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5657/1024) (10827/1048576) (by norm_num) hx22
  have hc22r : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7327861891/10000000000) := cos_encl2 _ (5657/1024) (isub (1796347713/2500000000) (7327861891/10000000000) (imul_nn (145128659/200000000) (7256819793/10000000000) pt297.1 hd22.1 (by norm_num)) (imul_nx (-35521049/5000000000) (35521049/5000000000) pt297.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6805006221/10000000000) := sin_encl2 _ (5657/1024) (iadd (-6955232591/10000000000) (-6805006221/10000000000) (imul_py (-860037849/1250000000) (-343996801/500000000) pt297.2 hd22.1 (by norm_num)) (imul_px (-74929799/10000000000) (74929799/10000000000) pt297.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1796347713/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7327861891/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6955232591/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6805006221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (208192831/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (108755479/1000000000) := imul_nn (208192831/2000000000) (108755479/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1032251513/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-197171391/2000000000) := imul_px (-1032251513/10000000000) (-197171391/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-362776181/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (137139283/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1765445323/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-728461807/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2363957/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2422585/16777216) := rpow_mid 23 (by norm_num) rp294 rp295 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (89773902643348430089/2048000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (402097/65536) (403471/65536) hx23r (by norm_num)
  have hd23 := dtrig _ (12587/2048) (687/65536) (by norm_num) hx23
  have hc23r : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920379287/10000000000) := cos_encl2 _ (12587/2048) (isub (1236395329/1250000000) (9920379287/10000000000) (imul_nn (4952749409/5000000000) (9906043101/10000000000) pt298.1 hd23.1 (by norm_num)) (imul_nx (-7168093/5000000000) (7168093/5000000000) pt298.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1263674719/10000000000) := sin_encl2 _ (12587/2048) (iadd (-367858941/2500000000) (-1263674719/10000000000) (imul_py (-1367592813/10000000000) (-136751767/1000000000) pt298.2 hd23.1 (by norm_num)) (imul_px (-103842951/10000000000) (103842951/10000000000) pt298.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1236395329/1250000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9920379287/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-367858941/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1263674719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (34842317/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1432476167/10000000000) := imul_nn (34842317/250000000) (1432476167/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-212471379/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-178055327/10000000000) := imul_px (-212471379/10000000000) (-178055327/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (1030916499/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1059086291/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-988958351/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-453258567/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2301905/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1179889/8388608) := rpow_mid 24 (by norm_num) rp300 rp301 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (181984896487160318263/4096000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (469183/1048576) (491329/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (469/1024) (11073/1048576) (by norm_num) hx24
  have hc24r : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4508021973/5000000000) := cos_encl2 _ (469/1024) (isub (8922158881/10000000000) (4508021973/5000000000) (imul_nn (56055321/62500000) (8969351467/10000000000) pt299.1 hd24.1 (by norm_num)) (imul_px (-46692479/10000000000) (46692479/10000000000) pt299.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2258168949/5000000000) := sin_encl2 _ (469/1024) (iadd (865331603/2000000000) (2258168949/5000000000) (imul_nn (4421374687/10000000000) (2210810613/5000000000) pt299.2 hd24.1 (by norm_num)) (imul_px (-369987/39062500) (369987/39062500) pt299.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8922158881/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4508021973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (865331603/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2258168949/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1224157937/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (634070103/5000000000) := imul_nn (1224157937/10000000000) (634070103/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (29681789/500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (635239769/10000000000) := imul_nn (29681789/500000000) (635239769/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (563768609/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (846578197/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-692140461/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-54255473/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1121959/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2301067/16777216) := rpow_mid 25 (by norm_num) rp303 rp304 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (23040310794921710041/512000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533767/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (2107/2048) (5625/524288) (by norm_num) hx25
  have hc25r : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8203611/15625000) := cos_encl2 _ (2107/2048) (isub (316636843/625000000) (8203611/15625000) (imul_nn (257905091/500000000) (1289599677/2500000000) pt302.1 hd25.1 (by norm_num)) (imul_px (-22978083/2500000000) (22978083/2500000000) pt302.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (107777423/125000000) := sin_encl2 _ (2107/2048) (iadd (531938347/625000000) (107777423/125000000) (imul_nn (8566357167/10000000000) (342674009/400000000) pt302.2 hd25.1 (by norm_num)) (imul_px (-11068723/2000000000) (11068723/2000000000) pt302.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (316636843/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (8203611/15625000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (531938347/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (107777423/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (677592383/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (720102637/10000000000) := imul_nn (677592383/10000000000) (720102637/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1138330489/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (591285399/5000000000) := imul_nn (1138330489/10000000000) (591285399/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (2932666819/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (164256617/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-245950433/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (911293433/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2189581/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2246035/16777216) := rpow_mid 26 (by norm_num) rp306 rp307 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (186568382056670010231/4096000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642265/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (1615/1024) (11495/1048576) (by norm_num) hx26
  have hc26r : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4610579/1000000000) := cos_encl2 _ (1615/1024) (isub (-43285833/2500000000) (4610579/1000000000) (imul_py (-1588017/250000000) (-31758431/5000000000) pt305.1 hd26.1 (by norm_num)) (imul_px (-27405663/2500000000) (27405663/2500000000) pt305.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (50002473/50000000) := sin_encl2 _ (1615/1024) (iadd (124981263/125000000) (50002473/50000000) (imul_nn (1999839477/2000000000) (1999959651/2000000000) pt305.2 hd26.1 (by norm_num)) (imul_nx (-139269/2000000000) (139269/2000000000) pt305.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-43285833/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (4610579/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (124981263/125000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (50002473/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-23179411/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (1543093/2500000000) := imul_px (-23179411/10000000000) (1543093/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1304896349/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (669403699/5000000000) := imul_nn (1304896349/10000000000) (669403699/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (181842963/625000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4112587797/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (264736479/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2250100831/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1574350017/10000000000) (-545528889/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (7402150877/5000000000) (31471747219/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (-301332343/5000000000) (20060209/1250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (12627287051/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (30541171113/10000000000) := iadd (12627287051/10000000000) (30541171113/10000000000) (iadd (13229951737/10000000000) (30380689441/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40675287461/10000000000) (7190251309/1250000000) hT hS26 (by norm_num)
  have f2 := imul_py (-34454669/400000000) (-198552359/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (16963652537/5000000000) (8702248087/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (6263399831/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (24456072123/10000000000) := isub (6263399831/10000000000) (24456072123/10000000000) (isub (41072392179/10000000000) (58383377197/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (79/128) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (15/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1181431/5000000000) (8873369/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (364854881/200000000) (117035333/62500000) hT hi26 (by norm_num)
  have hY := iadd (4560095297/2500000000) (18734526649/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-324206167/10000000000) (43165917/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-32032013/625000000) (-48933613/1000000000) hM hi26 (by norm_num)
  have hYI := isub (165129963/10000000000) (299422021/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-245/1024) (-237/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958702909947/10000000000) (-195678125441/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8191537857/2500000000) (4370880127/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (-12089843/100000000) (2270078989/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (16701731/39062500) (117035333/250000000) hwi hi26 (by norm_num)
  have hZ := iadd (766664709/2500000000) (4610785649/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-40525771/5000000000) (21582959/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-262232594633/10000000000) (-255339671467/10000000000) hw hi26 (by norm_num)
  have hZI := isub (10210344797/400000000) (32781772199/1250000000) g3 g4 (by norm_num)
  have hPR2 : (81746319/250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (10725268419/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1695528603/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (6303516351/2500000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (81746319/250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1695528603/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (79/128) (5/8) (28645/2048) (2246035/16777216) (81746319/250000000) (1695528603/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c90
end EM

#print axioms EM.RB2_H_c90.tile0
#print axioms EM.RB2_H_c90.tile1
#print axioms EM.RB2_H_c90.tile2
#print axioms EM.RB2_H_c90.tile3
#print axioms EM.RB2_H_c90.tile4
#print axioms EM.RB2_H_c90.tile5
#print axioms EM.RB2_H_c90.tile6
#print axioms EM.RB2_H_c90.tile7
#print axioms EM.RB2_H_c90.tile8
#print axioms EM.RB2_H_c90.tile9
