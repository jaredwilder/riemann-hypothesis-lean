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
namespace RB2_H_c93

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

theorem pt0 : ((-4935614839/5000000000) ≤ Real.cos (6763/2048) ∧ Real.cos (6763/2048) ≤ (-9871229677/10000000000)) ∧ ((-799816333/5000000000) ≤ Real.sin (6763/2048) ∧ Real.sin (6763/2048) ≤ (-319926533/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8699891109/10000000000) ≤ Real.cos (2689/1024) ∧ Real.cos (2689/1024) ≤ (-2174972777/2500000000)) ∧ ((4930709351/10000000000) ≤ Real.sin (2689/1024) ∧ Real.sin (2689/1024) ≤ (616338669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9489832147/10000000000) ≤ Real.cos (657/2048) ∧ Real.cos (657/2048) ≤ (2372458037/2500000000)) ∧ ((394158237/1250000000) ≤ Real.sin (657/2048) ∧ Real.sin (657/2048) ≤ (3153265897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1930108699/2000000000) ≤ Real.cos (6977/2048) ∧ Real.cos (6977/2048) ≤ (-4825271747/5000000000)) ∧ ((-163781131/625000000) ≤ Real.sin (6977/2048) ∧ Real.sin (6977/2048) ≤ (-524099619/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9376594703/10000000000) ≤ Real.cos (12141/2048) ∧ Real.cos (12141/2048) ≤ (586037169/625000000)) ∧ ((-434444181/1250000000) ≤ Real.sin (12141/2048) ∧ Real.sin (12141/2048) ≤ (-3475553447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1020630171/5000000000) ≤ Real.cos (1819/1024) ∧ Real.cos (1819/1024) ≤ (-2041260341/10000000000)) ∧ ((1957889233/2000000000) ≤ Real.sin (1819/1024) ∧ Real.sin (1819/1024) ≤ (4894723083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2568810529/5000000000) ≤ Real.cos (2689/512) ∧ Real.cos (2689/512) ≤ (5137621059/10000000000)) ∧ ((-8579326889/10000000000) ≤ Real.sin (2689/512) ∧ Real.sin (2689/512) ≤ (-1072415861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9107163293/10000000000) ≤ Real.cos (109/256) ∧ Real.cos (109/256) ≤ (4553581647/5000000000)) ∧ ((258145253/625000000) ≤ Real.sin (109/256) ∧ Real.sin (109/256) ≤ (4130324049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1719965021/10000000000) ≤ Real.cos (3571/2048) ∧ Real.cos (3571/2048) ≤ (-85998251/500000000)) ∧ ((4925487801/5000000000) ≤ Real.sin (3571/2048) ∧ Real.sin (3571/2048) ≤ (9850975603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2452708599/2500000000) ≤ Real.cos (6035/2048) ∧ Real.cos (6035/2048) ≤ (-1962166879/2000000000)) ∧ ((967926709/5000000000) ≤ Real.sin (6035/2048) ∧ Real.sin (6035/2048) ≤ (1935853419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 44 64 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (197481/1048576) :=
  rpow_hi 12 (by norm_num) (43/64) 43 64 (197481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (11/16) 44 64 (1438313/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (748565/4194304) :=
  rpow_hi 13 (by norm_num) (43/64) 43 64 (748565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((111903961/312500000) ≤ Real.cos (10401/2048) ∧ Real.cos (10401/2048) ≤ (3580926753/10000000000)) ∧ ((-9336860479/10000000000) ≤ Real.sin (10401/2048) ∧ Real.sin (10401/2048) ≤ (-4668430239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (11/16) 44 64 (2733735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2848823/16777216) :=
  rpow_hi 14 (by norm_num) (43/64) 43 64 (2848823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 41 64 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 40 64 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 41 64 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 40 64 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 41 64 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 40 64 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 41 64 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 40 64 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 41 64 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 40 64 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 41 64 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 40 64 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 41 64 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 40 64 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 41 64 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 40 64 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((7429037887/10000000000) ≤ Real.cos (751/1024) ∧ Real.cos (751/1024) ≤ (116078717/156250000)) ∧ ((3346991039/5000000000) ≤ Real.sin (751/1024) ∧ Real.sin (751/1024) ≤ (6693982079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 41 64 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 40 64 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 41 64 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 40 64 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 42 64 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 41 64 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 42 64 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 41 64 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 42 64 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 41 64 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 42 64 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 41 64 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 42 64 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 41 64 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 42 64 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 41 64 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 42 64 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 41 64 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 42 64 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 41 64 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 42 64 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 41 64 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 42 64 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 41 64 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-981549729/1000000000) ≤ Real.cos (1707/512) ∧ Real.cos (1707/512) ≤ (-9815497289/10000000000)) ∧ ((-478017583/2500000000) ≤ Real.sin (1707/512) ∧ Real.sin (1707/512) ≤ (-1912070331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-1787791229/2000000000) ≤ Real.cos (2741/1024) ∧ Real.cos (2741/1024) ≤ (-558684759/625000000)) ∧ ((4482751727/10000000000) ≤ Real.sin (2741/1024) ∧ Real.sin (2741/1024) ≤ (280171983/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((289652009/312500000) ≤ Real.cos (197/512) ∧ Real.cos (197/512) ≤ (9268864289/10000000000)) ∧ ((93835477/250000000) ≤ Real.sin (197/512) ∧ Real.sin (197/512) ≤ (3753419081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-942966447/1000000000) ≤ Real.cos (7129/2048) ∧ Real.cos (7129/2048) ≤ (-9429664469/10000000000)) ∧ ((-3328877889/10000000000) ≤ Real.sin (7129/2048) ∧ Real.sin (7129/2048) ≤ (-52013717/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((4815581819/5000000000) ≤ Real.cos (6155/1024) ∧ Real.cos (6155/1024) ≤ (9631163639/10000000000)) ∧ ((-134542623/500000000) ≤ Real.sin (6155/1024) ∧ Real.sin (6155/1024) ≤ (-2690852459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-363920657/1250000000) ≤ Real.cos (1911/1024) ∧ Real.cos (1911/1024) ≤ (-582273051/2000000000)) ∧ ((4783407581/5000000000) ≤ Real.sin (1911/1024) ∧ Real.sin (1911/1024) ≤ (9566815163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-8377505829/10000000000) ≤ Real.cos (7617/2048) ∧ Real.cos (7617/2048) ≤ (-2094376457/2500000000)) ∧ ((-5460530753/10000000000) ≤ Real.sin (7617/2048) ∧ Real.sin (7617/2048) ≤ (-85320793/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((5977073481/10000000000) ≤ Real.cos (10963/2048) ∧ Real.cos (10963/2048) ≤ (2988536741/5000000000)) ∧ ((-2004285917/2500000000) ≤ Real.sin (10963/2048) ∧ Real.sin (10963/2048) ≤ (-8017143667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((4309635041/5000000000) ≤ Real.cos (1089/2048) ∧ Real.cos (1089/2048) ≤ (8619270083/10000000000)) ∧ ((253516189/500000000) ≤ Real.sin (1089/2048) ∧ Real.sin (1089/2048) ≤ (5070323781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-2799056801/10000000000) ≤ Real.cos (1899/1024) ∧ Real.cos (1899/1024) ≤ (-3498821/12500000)) ∧ ((9600275049/10000000000) ≤ Real.sin (1899/1024) ∧ Real.sin (1899/1024) ≤ (192005501/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-5141580339/10000000000) ≤ Real.cos (8545/2048) ∧ Real.cos (8545/2048) ≤ (-2570790169/5000000000)) ∧ ((-8576954683/10000000000) ≤ Real.sin (8545/2048) ∧ Real.sin (8545/2048) ≤ (-4288477341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((4686892121/10000000000) ≤ Real.cos (5325/1024) ∧ Real.cos (5325/1024) ≤ (2343446061/5000000000)) ∧ ((-4416815659/5000000000) ≤ Real.sin (5325/1024) ∧ Real.sin (5325/1024) ≤ (-8833631317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((396855561/400000000) ≤ Real.cos (12611/2048) ∧ Real.cos (12611/2048) ≤ (4960694513/5000000000)) ∧ ((-1251415123/10000000000) ≤ Real.sin (12611/2048) ∧ Real.sin (12611/2048) ≤ (-625707561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 82 128 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((2:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (5409965/8388608) :=
  rpow_hi 2 (by norm_num) (81/128) 81 128 (5409965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 82 128 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((3:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (8371277/16777216) :=
  rpow_hi 3 (by norm_num) (81/128) 81 128 (8371277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 82 128 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((4:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (436123/1048576) :=
  rpow_hi 4 (by norm_num) (81/128) 81 128 (436123/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 82 128 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((5:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3029515/8388608) :=
  rpow_hi 5 (by norm_num) (81/128) 81 128 (3029515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 82 128 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((6:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1349697/4194304) :=
  rpow_hi 6 (by norm_num) (81/128) 81 128 (1349697/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 82 128 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((7:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (612127/2097152) :=
  rpow_hi 7 (by norm_num) (81/128) 81 128 (612127/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 82 128 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((8:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2250109/8388608) :=
  rpow_hi 8 (by norm_num) (81/128) 81 128 (2250109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 82 128 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((9:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (4176991/16777216) :=
  rpow_hi 9 (by norm_num) (81/128) 81 128 (4176991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 82 128 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((10:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1953789/8388608) :=
  rpow_hi 10 (by norm_num) (81/128) 81 128 (1953789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 82 128 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((11:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3678865/16777216) :=
  rpow_hi 11 (by norm_num) (81/128) 81 128 (3678865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 82 128 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((12:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (217611/1048576) :=
  rpow_hi 12 (by norm_num) (81/128) 81 128 (217611/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 82 128 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((13:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3309809/16777216) :=
  rpow_hi 13 (by norm_num) (81/128) 81 128 (3309809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 82 128 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((14:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1579087/8388608) :=
  rpow_hi 14 (by norm_num) (81/128) 81 128 (1579087/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-9797336209/10000000000) ≤ Real.cos (6847/2048) ∧ Real.cos (6847/2048) ≤ (-612333513/625000000)) ∧ ((-2003048483/10000000000) ≤ Real.sin (6847/2048) ∧ Real.sin (6847/2048) ≤ (-1001524241/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((4598814643/5000000000) ≤ Real.cos (413/1024) ∧ Real.cos (413/1024) ≤ (9197629287/10000000000)) ∧ ((981186001/2500000000) ≤ Real.sin (413/1024) ∧ Real.sin (413/1024) ≤ (784948801/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((-935597493/1000000000) ≤ Real.cos (7173/2048) ∧ Real.cos (7173/2048) ≤ (-9355974929/10000000000)) ∧ ((-3530684513/10000000000) ≤ Real.sin (7173/2048) ∧ Real.sin (7173/2048) ≤ (-110333891/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((4845789781/5000000000) ≤ Real.cos (6179/1024) ∧ Real.cos (6179/1024) ≤ (9691579563/10000000000)) ∧ ((-2464403697/10000000000) ≤ Real.sin (6179/1024) ∧ Real.sin (6179/1024) ≤ (-154025231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((-3157941493/10000000000) ≤ Real.cos (3875/2048) ∧ Real.cos (3875/2048) ≤ (-789485373/2500000000)) ∧ ((2372069317/2500000000) ≤ Real.sin (3875/2048) ∧ Real.sin (3875/2048) ≤ (9488277269/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-514067587/625000000) ≤ Real.cos (7673/2048) ∧ Real.cos (7673/2048) ≤ (-8225081391/10000000000)) ∧ ((-2843766697/5000000000) ≤ Real.sin (7673/2048) ∧ Real.sin (7673/2048) ≤ (-5687533393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((6209352241/10000000000) ≤ Real.cos (11023/2048) ∧ Real.cos (11023/2048) ≤ (3104676121/5000000000)) ∧ ((-1959654701/2500000000) ≤ Real.sin (11023/2048) ∧ Real.sin (11023/2048) ≤ (-7838618803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((1057731/1250000) ≤ Real.cos (1151/2048) ∧ Real.cos (1151/2048) ≤ (8461848001/10000000000)) ∧ ((5328895609/10000000000) ≤ Real.sin (1151/2048) ∧ Real.sin (1151/2048) ≤ (532889561/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-9988789913/10000000000) ≤ Real.cos (6337/2048) ∧ Real.cos (6337/2048) ≤ (-1248598739/1250000000)) ∧ ((473366761/10000000000) ≤ Real.sin (6337/2048) ∧ Real.sin (6337/2048) ≤ (236683381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-1212436871/2500000000) ≤ Real.cos (4307/1024) ∧ Real.cos (4307/1024) ≤ (-4849747483/10000000000)) ∧ ((-2186320387/2500000000) ≤ Real.sin (4307/1024) ∧ Real.sin (4307/1024) ≤ (-8745281547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((4994489391/10000000000) ≤ Real.cos (5361/1024) ∧ Real.cos (5361/1024) ≤ (312155587/625000000)) ∧ ((-8663433253/10000000000) ≤ Real.sin (5361/1024) ∧ Real.sin (5361/1024) ≤ (-2165858313/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((2489920907/2500000000) ≤ Real.cos (3171/512) ∧ Real.cos (3171/512) ≤ (9959683629/10000000000)) ∧ ((-448525923/5000000000) ≤ Real.sin (3171/512) ∧ Real.sin (3171/512) ≤ (-179410369/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 82 128 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((15:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3023257/16777216) :=
  rpow_hi 15 (by norm_num) (81/128) 81 128 (3023257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((717897073/1000000000) ≤ Real.cos (1577/2048) ∧ Real.cos (1577/2048) ≤ (7178970731/10000000000)) ∧ ((6961492601/10000000000) ≤ Real.sin (1577/2048) ∧ Real.sin (1577/2048) ≤ (3480746301/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 42 64 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 41 64 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((-400328163/10000000000) ≤ Real.cos (3299/2048) ∧ Real.cos (3299/2048) ≤ (-200164081/5000000000)) ∧ ((1998396731/2000000000) ≤ Real.sin (3299/2048) ∧ Real.sin (3299/2048) ≤ (1248997957/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 42 64 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 41 64 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (4902976581684185529/512000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452897/1048576) (3472415/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6763/2048) (9759/1048576) (by norm_num) hx2
  have hc2r : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9855914527/10000000000) := cos_encl2 _ (6763/2048) (isub (-154470583/156250000) (-9855914527/10000000000) (imul_py (-4935614839/5000000000) (-9870802161/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7443817/5000000000) (7443817/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753846381/5000000000) := sin_encl2 _ (6763/2048) (iadd (-169150329/1000000000) (-753846381/5000000000) (imul_py (-799816333/5000000000) (-799781693/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2870957/312500000) (2870957/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9855914527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-753846381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-124108449/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1529955207/2500000000) := imul_px (-124108449/200000000) (-1529955207/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1061740637/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-936169803/10000000000) := imul_px (-1061740637/10000000000) (-936169803/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (75891551/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (970044793/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1061740637/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-936169803/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (7771034023887283583/512000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2738281/1048576) (2768791/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2689/1024) (15255/1048576) (by norm_num) hx3
  have hc3r : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431361849/500000000) := cos_encl2 _ (2689/1024) (isub (-8771624557/10000000000) (-431361849/500000000) (imul_py (-8699891109/10000000000) (-2174742607/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8966681/1250000000) (8966681/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5057277993/10000000000) := sin_encl2 _ (2689/1024) (iadd (480361891/1000000000) (5057277993/10000000000) (imul_nn (4930187551/10000000000) (616338669/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-126568641/10000000000) (126568641/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-431361849/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5057277993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4192898103/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4053691933/10000000000) := imul_px (-4192898103/10000000000) (-4053691933/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (45141663/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (302176797/1250000000) := imul_nn (45141663/200000000) (302176797/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-398320553/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-173512761/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1195342513/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1481244573/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (9805953163374949413/512000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317035/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (657/2048) (19349/1048576) (by norm_num) hx4
  have hc4r : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9548018243/10000000000) := cos_encl2 _ (657/2048) (isub (9430030407/10000000000) (9548018243/10000000000) (imul_nn (4744108251/5000000000) (2372458037/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11637219/2000000000) (11637219/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (665675679/2000000000) := sin_encl2 _ (657/2048) (iadd (1488808277/5000000000) (665675679/2000000000) (imul_nn (788182263/2500000000) (3153265897/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-87556249/5000000000) (87556249/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9548018243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (665675679/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3635772601/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3761874739/10000000000) := imul_nn (3635772601/10000000000) (3761874739/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1148027759/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1311365593/10000000000) := imul_nn (1148027759/10000000000) (1311365593/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (202340753/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1794180989/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (73230321/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1396305083/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (22768718147192013549/1024000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774985/524288) (1797239/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6977/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592755091/10000000000) := cos_encl2 _ (6977/2048) (isub (-1941231701/2000000000) (-9592755091/10000000000) (imul_py (-1930108699/2000000000) (-9648370101/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5561501/1000000000) (5561501/1000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-241509379/1000000000) := sin_encl2 _ (6977/2048) (iadd (-35316403/125000000) (-241509379/1000000000) (imul_py (-163781131/625000000) (-1309953967/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3200221/156250000) (3200221/156250000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592755091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241509379/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3291751783/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1586248869/5000000000) := imul_px (-3291751783/10000000000) (-1586248869/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-958177903/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-798715229/10000000000) := imul_px (-958177903/10000000000) (-798715229/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10859947/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5198303/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1385192369/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1993894937/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (25348021211156080787/1024000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6191179/1048576) (6241205/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12141/2048) (25013/1048576) (by norm_num) hx6
  have hc6r : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891900289/2000000000) := cos_encl2 _ (12141/2048) (isub (9291020201/10000000000) (1891900289/2000000000) (imul_nn (4686963471/5000000000) (586037169/625000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-82906741/10000000000) (82906741/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3250892919/10000000000) := sin_encl2 _ (12141/2048) (iadd (-231201571/625000000) (-3250892919/10000000000) (imul_py (-434444181/1250000000) (-3474564607/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-27958961/1250000000) (27958961/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891900289/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3250892919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (169419831/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2838233387/10000000000) := imul_nn (169419831/625000000) (2838233387/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1109917299/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-237117439/2500000000) := imul_px (-1109917299/10000000000) (-237117439/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2656417561/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3254097627/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (27527507/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1045425181/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835613/1048576) (1889699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1819/1024) (27043/1048576) (by norm_num) hx7
  have hc7r : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894054783/5000000000) := cos_encl2 _ (1819/1024) (isub (-2293732259/10000000000) (-894054783/5000000000) (imul_py (-1020630171/5000000000) (-2040581483/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-252471917/10000000000) (252471917/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842090709/10000000000) := sin_encl2 _ (1819/1024) (iadd (9733545969/10000000000) (9842090709/10000000000) (imul_nn (611636907/625000000) (4894723083/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-52644543/10000000000) (52644543/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-894054783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9842090709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-19390667/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-469233471/10000000000) := imul_px (-19390667/312500000) (-469233471/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (319283117/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (41601347/156250000) := imul_nn (319283117/1250000000) (41601347/156250000) hp7 hs7 (by norm_num)
  have hS7 : (2035916217/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (696216039/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1414770003/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3707911389/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770283/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1855/512) (28757/1048576) (by norm_num) hx8
  have hc8r : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746579153/2000000000) := cos_encl2 _ (1855/512) (isub (-1123777531/1250000000) (-1746579153/2000000000) (imul_py (-110790307/125000000) (-8859891453/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-15874461/1250000000) (15874461/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87717441/200000000) := sin_encl2 _ (1855/512) (iadd (-487375801/1000000000) (-87717441/200000000) (imul_py (-4630685739/10000000000) (-4628944321/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-243072271/10000000000) (243072271/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1746579153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-87717441/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-222334603/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1045330613/5000000000) := imul_px (-222334603/1000000000) (-1045330613/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1205315357/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-262495193/2500000000) := imul_px (-1205315357/10000000000) (-262495193/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-187429813/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (69420293/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1624224649/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2657930617/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (7771034023890565687/256000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476563/1048576) (5537581/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2689/512) (30509/1048576) (by norm_num) hx9
  have hc9r : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5387242149/10000000000) := cos_encl2 _ (2689/512) (isub (4885825323/10000000000) (5387242149/10000000000) (imul_nn (5135446413/10000000000) (5137621059/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24962109/1000000000) (24962109/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8426213021/10000000000) := sin_encl2 _ (2689/512) (iadd (-272775291/312500000) (-8426213021/10000000000) (imul_py (-8579326889/10000000000) (-2143923861/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-149482423/10000000000) (149482423/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5387242149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8426213021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1078688219/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (246186957/2000000000) := imul_nn (1078688219/10000000000) (246186957/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3116331/15625000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1860331903/10000000000) := imul_px (-3116331/15625000) (-1860331903/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (445629203/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (385027543/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-370227191/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (398799357/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (3257467131057352717/102400000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (478455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (109/256) (31991/1048576) (by norm_num) hx10
  have hc10r : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (923317533/1000000000) := cos_encl2 _ (109/256) (isub (2244228197/2500000000) (923317533/1000000000) (imul_nn (1137865603/1250000000) (4553581647/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-31503009/2500000000) (31503009/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4408174449/10000000000) := sin_encl2 _ (109/256) (iadd (3850551397/10000000000) (4408174449/10000000000) (imul_nn (4128401797/10000000000) (4130324049/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-347313/12500000) (347313/12500000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (923317533/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4408174449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (46085757/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (196551503/1000000000) := imul_nn (46085757/250000000) (196551503/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (790719839/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (14662367/156250000) := imul_nn (790719839/10000000000) (14662367/156250000) hp10 hs10 (by norm_num)
  have hS10 : (1367344343/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (778130549/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (52561581/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (867995101/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (16961512212132649399/512000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (930759/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3571/2048) (16583/524288) (by norm_num) hx11
  have hc11r : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70376131/500000000) := cos_encl2 _ (3571/2048) (isub (-2031547069/10000000000) (-70376131/500000000) (imul_py (-1719965021/10000000000) (-429776167/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9736939/312500000) (9736939/312500000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (154771521/156250000) := sin_encl2 _ (3571/2048) (iadd (9791646259/10000000000) (154771521/156250000) (imul_nn (307689/312500) (9850975603/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-54401741/10000000000) (54401741/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-70376131/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (154771521/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-405640733/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-270705809/10000000000) := imul_px (-405640733/10000000000) (-270705809/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1883206341/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1977815127/10000000000) := imul_nn (1883206341/10000000000) (1977815127/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2329047953/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (452493367/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2303698989/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3713805329/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (197481/1048576) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055447/1048576) (3124393/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6035/2048) (34473/1048576) (by norm_num) hx12
  have hc12r : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948377863/2000000000) := cos_encl2 _ (6035/2048) (isub (-4937238771/5000000000) (-1948377863/2000000000) (imul_py (-2452708599/2500000000) (-9805532461/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-31821573/5000000000) (31821573/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (451678911/2000000000) := sin_encl2 _ (6035/2048) (iadd (322453223/2000000000) (451678911/2000000000) (imul_nn (1934807251/10000000000) (1935853419/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20158821/625000000) (20158821/625000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1948377863/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (451678911/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-464921403/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-55151299/312500000) := imul_px (-464921403/2500000000) (-55151299/312500000) hp12 hc12 (by norm_num)
  have hi12 : (146039139/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (425329223/10000000000) := imul_nn (146039139/5000000000) (425329223/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (469362341/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (231888171/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2595777267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (517391819/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1438313/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (748565/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (36286338559995094053/1024000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4215101/1048576) (4286147/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4151/1024) (35523/1048576) (by norm_num) hx13
  have hc13r : (-6388622767/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5849304543/10000000000) := cos_encl2 _ (4151/1024) (isub (-6388622767/10000000000) (-5849304543/10000000000) (imul_py (-6120719807/10000000000) (-6117207503/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-3348787/125000000) (3348787/125000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8115374459/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7696128719/10000000000) := sin_encl2 _ (4151/1024) (iadd (-8115374459/10000000000) (-7696128719/10000000000) (imul_py (-988502569/1250000000) (-3951741313/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-207353907/10000000000) (207353907/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6388622767/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5849304543/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8115374459/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7696128719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1140189029/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1002923341/10000000000) := imul_px (-1140189029/10000000000) (-1002923341/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-724182759/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-659790157/5000000000) := imul_px (-724182759/5000000000) (-659790157/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-10481667/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (852182027/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1147411749/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1409777119/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2733735/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2848823/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (466684300525672313/12800000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288787/1048576) (5361837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10401/2048) (36525/1048576) (by norm_num) hx14
  have hc14r : (813380971/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3906157189/10000000000) := cos_encl2 _ (10401/2048) (isub (813380971/2500000000) (3906157189/10000000000) (imul_nn (44734429/125000000) (3580926753/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-81307609/2500000000) (81307609/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4730797369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-184129237/200000000) := sin_encl2 _ (10401/2048) (iadd (-4730797369/5000000000) (-184129237/200000000) (imul_py (-9336860479/10000000000) (-9331196109/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-124734259/10000000000) (124734259/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (813380971/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3906157189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4730797369/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-184129237/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (530139929/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (331638767/5000000000) := imul_nn (530139929/10000000000) (331638767/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1606607957/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-375032827/2500000000) := imul_px (-1606607957/10000000000) (-375032827/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-140686759/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1515459561/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-28699763/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (131942293/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-497260169/10000000000) (46162843/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-6356100637/10000000000) (1826318419/1000000000) hT hI14 (by norm_num)
  have e3 := icmul (3710979503/5000000000) (2321471369/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2842991/50000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (27595232509/10000000000) := iadd (2842991/50000000) (27595232509/10000000000) (iadd (-3426680403/5000000000) (18309347033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-973678771/5000000000) (2622085427/1250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-432935649/10000000000) (37668439/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-11246255699/5000000000) (-2625229789/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (9451903507/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (43902130463/10000000000) := isub (9451903507/5000000000) (43902130463/10000000000) (isub (-1049015649/5000000000) (4281923813/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-217637941/10000000000) (-165668727/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-22238340999/10000000000) (-20724958607/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-1122798947/500000000) (-10445313667/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7324110913/10000000000) (4590476449/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (468791033/10000000000) (131792059/2500000000) hM hi14 (by norm_num)
  have hYI := isub (6796942677/10000000000) (1742432373/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918209266663/10000000000) (-1910760583877/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (949810791/200000000) (25953369141/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-127230511209/10000000000) (-101297048027/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-66715023/80000000) (-7124204521/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-33892472271/2500000000) (-27105313137/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1258831563/5000000000) (3442857337/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (71659794349/2500000000) (154090513551/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-38207920497/1250000000) (-283196320059/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10206948241/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (38177857381/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2545660259/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (4852245843/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10206948241/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2545660259/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (43/64) (11/16) (7087/512) (2848823/16777216) (10206948241/10000000000) (2545660259/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6391210877/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6311830723/10000000000) := imul_px (-6391210877/10000000000) (-6311830723/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1154667761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-270703859/2500000000) := imul_px (-1154667761/10000000000) (-270703859/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3608789123/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3688169277/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1154667761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-270703859/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4448393521/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-216886439/500000000) := imul_px (-4448393521/10000000000) (-216886439/500000000) hp3 hc3 (by norm_num)
  have hi3 : (578454251/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1209863401/5000000000) := imul_nn (578454251/2500000000) (1209863401/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-419802199/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-649559503/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1159149243/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (668455683/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (385421033/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1982853613/5000000000) := imul_nn (385421033/1000000000) (1982853613/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (273456271/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (735734839/5000000000) := imul_nn (273456271/2000000000) (735734839/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (753651483/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3316147723/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1263215299/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (702095261/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3508619939/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1699478031/5000000000) := imul_px (-3508619939/10000000000) (-1699478031/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1107302841/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1006741719/10000000000) := imul_px (-1107302841/10000000000) (-1006741719/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-494014007/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-82808339/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1419127757/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (72065573/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (600051207/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3109998341/10000000000) := imul_nn (600051207/2000000000) (3109998341/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-212533601/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-24044901/250000000) := imul_px (-212533601/2000000000) (-24044901/250000000) hp6 hs6 (by norm_num)
  have hS6 : (626560507/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1513595001/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (44557469/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (167968657/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-376690909/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-658959559/10000000000) := imul_px (-376690909/5000000000) (-658959559/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1390189441/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2884894631/10000000000) := imul_nn (1390189441/5000000000) (2884894631/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (175286021/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2368230443/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1568419317/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (931184479/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1190681697/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-567150479/2500000000) := imul_px (-1190681697/5000000000) (-567150479/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-278625563/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1285234039/10000000000) := imul_px (-278625563/2000000000) (-1285234039/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-39281449/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (99628527/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1743710819/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2439503877/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (658675861/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (712665083/5000000000) := imul_nn (658675861/5000000000) (712665083/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-533690603/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1011552163/5000000000) := imul_px (-533690603/2500000000) (-1011552163/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (344424269/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1524958693/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-391051593/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (416399551/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (505565969/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (212933103/1000000000) := imul_nn (505565969/2500000000) (212933103/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (3934859/39062500) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1108611767/10000000000) := imul_nn (3934859/39062500) (1108611767/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1355556207/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3654289723/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (616272311/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (762505659/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-522627711/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-436747361/10000000000) := imul_px (-522627711/10000000000) (-436747361/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1046191909/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1094010641/5000000000) := imul_nn (1046191909/5000000000) (1094010641/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2188484703/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1608771181/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2708656129/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (18565163/50000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-419734199/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-80350537/400000000) := imul_px (-419734199/2000000000) (-80350537/400000000) hp12 hc12 (by norm_num)
  have hi12 : (261934063/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (341229923/10000000000) := imul_nn (261934063/10000000000) (341229923/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (22453427/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1208778937/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (185661887/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4054262523/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-29437521/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-269347181/2500000000) := imul_px (-29437521/250000000) (-269347181/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-52237383/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1568338147/10000000000) := imul_px (-52237383/312500000) (-1568338147/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-271921783/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (131390213/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (81187121/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (310740547/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (719744359/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (811597489/10000000000) := imul_nn (719744359/10000000000) (811597489/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-442369643/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-334303831/2000000000) := imul_px (-442369643/2500000000) (-334303831/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-367942773/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (471493851/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-117621159/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (814405221/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp79 rp80 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt78.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt78.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt78.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt78.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (344743357/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1811522721/10000000000) := imul_nn (344743357/2000000000) (1811522721/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-39243571/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-313572051/10000000000) := imul_px (-39243571/1000000000) (-313572051/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (338943503/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2754510423/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-431460173/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (50083317/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1032941409/10000000000) (-97446257/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-597787227/500000000) (6939033789/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1034230071/400000000) (5434568163/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6433532913/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (33624643319/10000000000) := iadd (6433532913/5000000000) (33624643319/10000000000) (iadd (-12988685949/10000000000) (806475313/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9383174241/5000000000) (2385230507/625000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-187812439/10000000000) (32359513/1000000000) hM hI15 (by norm_num)
  have f3 := icmul (-117730713/200000000) (-940716153/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23146334117/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44238036201/10000000000) := isub (23146334117/10000000000) (44238036201/10000000000) (isub (2305344169/1250000000) (38351500551/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-679321021/10000000000) (-619460719/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-2718594549/5000000000) (-868080127/2000000000) hT hi15 (by norm_num)
  have hY := iadd (-6116510119/10000000000) (-2479930677/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23859337607/10000000000) (25098611919/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (22537991/2000000000) (574857/39062500) hM hi15 (by norm_num)
  have hYI := isub (4742434843/2000000000) (6246480491/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384401436329/2000000000) (-1918199501037/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34604492187/10000000000) (38967132569/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-87043991987/2500000000) (-330643267691/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-764604717/5000000000) (-542550079/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-174852588691/5000000000) (-331728367849/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5964834401/10000000000) (7058984603/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (7518671897/1250000000) (4714151581/625000000) hw hi15 (by norm_num)
  have hZI := isub (-13892318179/2000000000) (-53090390573/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13404189961/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (34839963003/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10267475407/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (401087531/125000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13404189961/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10267475407/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (41/64) (28375/2048) (771975/4194304) (13404189961/10000000000) (10267475407/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt81.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt81.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-319072297/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6301444089/10000000000) := imul_px (-319072297/500000000) (-6301444089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-605627783/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14222401/125000000) := imul_px (-605627783/5000000000) (-14222401/125000000) hp2 hs2 (by norm_num)
  have hS2 : (180927703/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3698555911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-605627783/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14222401/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2241006807/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4372484993/10000000000) := imul_px (-2241006807/5000000000) (-4372484993/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1125123379/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2354089903/10000000000) := imul_nn (1125123379/5000000000) (2354089903/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-431729777/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-336964541/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (129873899/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1216297823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (382714751/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1969392527/5000000000) := imul_nn (382714751/1000000000) (1969392527/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1439849429/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1543475351/10000000000) := imul_nn (1439849429/10000000000) (1543475351/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (740921989/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (816213993/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2478840621/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1379886587/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3485728813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3374876879/10000000000) := imul_px (-3485728813/10000000000) (-3374876879/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-295557033/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1079716239/10000000000) := imul_px (-295557033/2500000000) (-1079716239/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-522040857/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-110020907/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1296612489/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (336011387/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt85.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt85.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1511734321/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (391562777/1250000000) := imul_nn (1511734321/5000000000) (391562777/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-495320023/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-222525413/2500000000) := imul_px (-495320023/5000000000) (-222525413/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (500285557/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3022481309/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (305972443/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (789955283/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-165544841/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-182683967/2500000000) := imul_px (-165544841/2000000000) (-182683967/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (690105009/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (5598567/19531250) := imul_nn (690105009/2500000000) (5598567/19531250) hp7 hs7 (by norm_num)
  have hS7 : (83685179/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2291745441/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3066392479/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3656421587/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt87.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2344272307/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-446157111/2000000000) := imul_px (-2344272307/10000000000) (-446157111/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1456852241/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1347611113/10000000000) := imul_px (-1456852241/10000000000) (-1347611113/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-670568727/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (30479943/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (804770119/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1154405237/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (344104767/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (296969173/2000000000) := imul_nn (344104767/2500000000) (296969173/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2094454053/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-991371813/5000000000) := imul_px (-2094454053/10000000000) (-991371813/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (705850341/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1545805751/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-96982763/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (10189589/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt89.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1988928369/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2096786493/10000000000) := imul_nn (1988928369/10000000000) (2096786493/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (534477291/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (585821249/5000000000) := imul_nn (534477291/5000000000) (585821249/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (269477871/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (910648061/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (584040767/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (748854673/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-591382071/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-251662091/5000000000) := imul_px (-591382071/10000000000) (-251662091/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2075337211/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (434509729/2000000000) := imul_nn (2075337211/10000000000) (434509729/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2103396639/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1569634031/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1329688989/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3670257991/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1053222763/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-126152203/625000000) := imul_px (-1053222763/5000000000) (-126152203/625000000) hp12 hc12 (by norm_num)
  have hi12 : (97931241/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (272637809/10000000000) := imul_nn (97931241/5000000000) (272637809/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-3048887/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (560416407/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (142762023/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (19714479/50000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp73 rp74 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-35063733/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1022490503/10000000000) := imul_px (-35063733/312500000) (-1022490503/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1708561523/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1605418141/10000000000) := imul_px (-1708561523/10000000000) (-1605418141/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1125088343/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (98342311/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1146678937/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2337477659/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp76 rp77 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt93.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt93.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt93.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt93.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (155651849/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (871389311/10000000000) := imul_nn (155651849/2000000000) (871389311/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1742362531/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-410893857/2500000000) := imul_px (-1742362531/10000000000) (-410893857/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-173414549/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (484865811/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-297841797/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (693902231/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp79 rp80 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt94.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt94.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (347208731/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (182201501/1000000000) := imul_nn (347208731/2000000000) (182201501/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-81997203/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-251600411/10000000000) := imul_px (-81997203/2500000000) (-251600411/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1389214557/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (348968329/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-461836203/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (22115091/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp96 rp97 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt95.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt95.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt95.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt95.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (49463699/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (166874877/1250000000) := imul_nn (49463699/400000000) (166874877/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1109898243/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1207442923/10000000000) := imul_nn (1109898243/10000000000) (1207442923/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (328225879/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (257921603/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (186225837/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1649744743/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp99 rp100 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt98.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt98.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt98.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt98.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-9218751/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (13443919/5000000000) := imul_px (-9218751/2500000000) (13443919/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (813975587/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (425531663/2500000000) := imul_nn (813975587/5000000000) (425531663/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (647233007/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2076816743/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1814177011/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (670374279/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-778806279/5000000000) (-930397447/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (12567693527/5000000000) (46484302423/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-156718767/2500000000) (228546623/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (5737724857/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (23005499111/5000000000) := iadd (5737724857/2500000000) (23005499111/5000000000) (iadd (736805453/312500000) (2847119061/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17934801341/5000000000) (720040883/125000000) hT hS17 (by norm_num)
  have f2 := imul_py (-628475887/5000000000) (-651969863/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (13837584979/5000000000) (7234038271/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7585419461/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3898131557/1250000000) := isub (7585419461/10000000000) (3898131557/1250000000) (isub (7304314509/2000000000) (29430111207/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-504147/500000000) (13828127/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (22555231719/10000000000) (11802685833/5000000000) hT hi17 (by norm_num)
  have hY := iadd (22545148779/10000000000) (23619199793/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-255694303/5000000000) (372884949/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-127659499/2000000000) (-585044953/10000000000) hM hi17 (by norm_num)
  have hYI := isub (73656347/10000000000) (252795611/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385132417679/2000000000) (-480462732911/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (34637451171/10000000000) (19502105713/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-1294422257/2500000000) (3550439861/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (5638807929/10000000000) (6639010781/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (461118901/10000000000) (13739890503/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-71914023/5000000000) (26218473/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-327772076341/10000000000) (-156433974021/5000000000) hw hi17 (by norm_num)
  have hZI := isub (78181029999/2500000000) (327876950233/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11143559917/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (17402888119/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8612789611/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (8188866059/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11143559917/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8612789611/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (5/8) (41/64) (14201/1024) (1427775/8388608) (11143559917/10000000000) (8612789611/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6322364843/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6243840141/10000000000) := imul_px (-6322364843/10000000000) (-6243840141/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-17847339/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1071151427/10000000000) := imul_px (-17847339/156250000) (-1071151427/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3677635157/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3756159859/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-17847339/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1071151427/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1093171293/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4263903461/10000000000) := imul_px (-1093171293/2500000000) (-4263903461/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1137218673/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (594636213/2500000000) := imul_nn (1137218673/5000000000) (594636213/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-139010003/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-253871801/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (22644153/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (52295737/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (942905733/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (388073011/1000000000) := imul_nn (942905733/2500000000) (388073011/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (133798347/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (179992381/1250000000) := imul_nn (133798347/1000000000) (179992381/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3076572917/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (843246627/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (30877389/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2747332473/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-855371843/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3314546227/10000000000) := imul_px (-855371843/2500000000) (-3314546227/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-13497553/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-122717531/1250000000) := imul_px (-13497553/125000000) (-122717531/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-68982891/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (58440281/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4344959/31250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (70623689/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2917425363/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3024137403/10000000000) := imul_nn (2917425363/10000000000) (3024137403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1033329831/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-467621451/5000000000) := imul_px (-1033329831/10000000000) (-467621451/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (643127727/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (770644421/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (357057049/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (830349323/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt54.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-182705013/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-127845117/2000000000) := imul_px (-182705013/2500000000) (-127845117/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1348557203/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (279849977/1000000000) := imul_nn (1348557203/5000000000) (279849977/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (230211357/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2443352099/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (610834291/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3628849093/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-461046691/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-439215391/2000000000) := imul_px (-461046691/2000000000) (-439215391/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-674295417/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1244146377/10000000000) := imul_px (-674295417/5000000000) (-1244146377/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-463542599/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (30909393/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1705580621/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (596175679/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (159111549/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (344306677/2500000000) := imul_nn (159111549/1250000000) (344306677/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-206271633/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1954826537/10000000000) := imul_px (-206271633/1000000000) (-1954826537/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (809349793/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (406125463/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-357135709/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (429876179/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (390160117/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2054083917/10000000000) := imul_nn (390160117/2000000000) (2054083917/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (971726827/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1069435221/10000000000) := imul_nn (971726827/10000000000) (1069435221/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1380075189/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3678585769/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (307295559/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (7496557/50000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt66.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-251704361/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-420686367/10000000000) := imul_px (-251704361/5000000000) (-420686367/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2015438273/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1053779749/5000000000) := imul_nn (2015438273/10000000000) (1053779749/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (282092707/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1628949701/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2630029391/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1803435449/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-403749669/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1932264259/10000000000) := imul_px (-403749669/2000000000) (-1932264259/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (251958903/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (328235033/10000000000) := imul_nn (251958903/10000000000) (328235033/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (237993311/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1325635143/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1440994147/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3935105931/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt72.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt72.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt72.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt72.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-141405369/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1035063521/10000000000) := imul_px (-141405369/1250000000) (-1035063521/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1605927927/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1506726003/10000000000) := imul_px (-1605927927/10000000000) (-1506726003/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-893249641/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (145285811/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1276060367/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (303547491/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt75.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt75.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt75.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt75.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (690669099/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (194702939/2500000000) := imul_nn (690669099/10000000000) (194702939/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-339599551/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-200499423/1250000000) := imul_px (-339599551/2000000000) (-200499423/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-101290271/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (534691689/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-105484347/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (25762017/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-96077413/2500000000) (72802383/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-584593427/1000000000) (2855457939/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (4834683693/5000000000) (1362920573/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (429890433/1250000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (22397998723/10000000000) := iadd (429890433/1250000000) (22397998723/10000000000) (iadd (-3115121961/5000000000) (11494634139/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2806749453/10000000000) (1852035727/1250000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-74065799/2500000000) (151633749/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-2377196857/1000000000) (-1403495961/625000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (9748776087/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (19442258791/5000000000) := isub (9748776087/5000000000) (19442258791/5000000000) (isub (-1479191601/5000000000) (3778137253/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-11195419/400000000) (-118708751/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-5881431433/2500000000) (-22202178293/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-23805611207/10000000000) (-4487919159/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (18672073/19531250) (10790421669/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (551373413/10000000000) (76277243/1250000000) hM hi14 (by norm_num)
  have hYI := isub (1118735429/1250000000) (159985129/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1921963236333/10000000000) (-479538888931/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3893005371/1000000000) (8659362793/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-74842378153/5000000000) (-132481076941/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1837947323/2500000000) (-1561090661/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (-78518272799/5000000000) (-27745087917/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2688778511/10000000000) (843001693/2500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (307671265717/10000000000) (326348926049/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-161830073769/5000000000) (-60859851789/2000000000) g3 g4 (by norm_num)
  have hPR2 : (6862090009/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (33475057663/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3112869887/2500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (16299135377/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6862090009/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3112869887/2500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (41/64) (21/32) (28375/2048) (3093727/16777216) (6862090009/5000000000) (3112869887/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt81.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt81.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt81.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt81.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6312705093/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6233565391/10000000000) := imul_px (-6312705093/10000000000) (-6233565391/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-599103969/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-562767933/5000000000) := imul_px (-599103969/5000000000) (-562767933/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3687294907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3766434609/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-599103969/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-562767933/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt82.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt82.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt82.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt82.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4405733077/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2149034073/5000000000) := imul_px (-4405733077/10000000000) (-2149034073/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (69123407/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (578506261/2500000000) := imul_nn (69123407/312500000) (578506261/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-71843817/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-531633537/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (506870543/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (594244589/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt83.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (374514001/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1927192413/5000000000) := imul_nn (374514001/1000000000) (1927192413/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (176124571/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (188800223/1250000000) := imul_nn (176124571/1250000000) (188800223/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (37833773/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3322751289/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1211368827/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1349445481/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-42489559/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-822766257/2500000000) := imul_px (-42489559/125000000) (-822766257/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1152868847/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-263225629/2500000000) := imul_px (-1152868847/10000000000) (-263225629/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-2327893/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (31686261/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1269868807/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (822994223/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt85.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt85.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt85.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt85.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2939997119/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3046019991/10000000000) := imul_nn (2939997119/10000000000) (3046019991/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-963290423/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-865527843/10000000000) := imul_px (-963290423/10000000000) (-865527843/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2567534239/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (769426563/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19161149/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (780460603/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt86.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-200734021/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-708852397/10000000000) := imul_px (-200734021/2500000000) (-708852397/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2677753271/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390311661/5000000000) := imul_nn (2677753271/10000000000) (1390311661/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (352919631/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (473770771/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (596866331/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (142443357/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt87.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt87.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt87.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt87.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-453865627/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1079734773/5000000000) := imul_px (-453865627/2000000000) (-1079734773/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-28205561/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-652264659/5000000000) := imul_px (-28205561/200000000) (-652264659/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-25236499/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (209384309/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (314810721/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2256554607/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1329966273/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (358683453/2500000000) := imul_nn (1329966273/10000000000) (358683453/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2023768339/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1915827971/10000000000) := imul_px (-2023768339/10000000000) (-1915827971/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (825236293/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1644118121/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-224857367/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (85181659/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt89.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt89.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt89.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt89.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (239830387/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2022689451/10000000000) := imul_nn (239830387/1250000000) (2022689451/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (16112181/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (282559637/2500000000) := imul_nn (16112181/156250000) (282559637/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2743879389/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (916701893/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (11629297/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (22983831/156250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-22785389/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-96962977/2000000000) := imul_px (-22785389/400000000) (-96962977/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (99950927/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2092655849/10000000000) := imul_nn (99950927/500000000) (2092655849/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (271780583/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3181992687/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (258048339/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3563621033/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt91.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt91.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt91.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt91.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1013113401/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-242695969/1250000000) := imul_px (-1013113401/5000000000) (-242695969/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (94201753/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (131127539/5000000000) := imul_nn (94201753/5000000000) (131127539/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (74008931/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (248084987/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (173055431/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3825876111/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1077960357/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-122790247/1250000000) := imul_px (-1077960357/10000000000) (-122790247/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1641441021/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-154234931/1000000000) := imul_px (-1641441021/10000000000) (-154234931/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-185988499/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (258102959/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9019567/80000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2283526801/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt93.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt93.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt93.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt93.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (37341009/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (167237639/2000000000) := imul_nn (37341009/500000000) (167237639/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-417994277/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1577180489/10000000000) := imul_px (-417994277/2500000000) (-1577180489/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-36624463/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (547145577/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-544531233/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (88293289/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt94.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt94.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt94.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt94.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (832059163/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (10915801/62500000) := imul_nn (832059163/5000000000) (10915801/62500000) hp15 hc15 (by norm_num)
  have hi15 : (-314400097/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-48235291/2000000000) := imul_px (-314400097/10000000000) (-48235291/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1480996011/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1420409657/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-85893133/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (465169857/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1020919441/10000000000) (-254546189/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11911800603/10000000000) (3225525947/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (2496177489/1000000000) (32747403/12500000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6014527423/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (8034970479/2500000000) := iadd (6014527423/5000000000) (8034970479/2500000000) (iadd (-3233180011/2500000000) (1485489879/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10259585403/5000000000) (39396948319/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-83585209/5000000000) (308678447/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-943200291/2000000000) (-144705873/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1489258699/625000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (345938439/78125000) := isub (1489258699/625000000) (345938439/78125000) (isub (20210492359/10000000000) (39564118737/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-313829279/5000000000) (-286020337/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4360152127/10000000000) (-3341495073/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-997562137/2000000000) (-3913535747/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2882040863/1250000000) (24221139063/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (41452203/5000000000) (22597507/2000000000) hM hi15 (by norm_num)
  have hYI := isub (22943339369/10000000000) (24138234657/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925618143083/10000000000) (-1921806986331/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4870891571/1250000000) (5417251587/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-336314631231/10000000000) (-159905711249/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-68127377/500000000) (-939795489/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-337677178771/10000000000) (-320751217987/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6484591941/10000000000) (3784552979/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (9269891923/2000000000) (30270726549/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-54056861157/10000000000) (-38780353657/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1513729799/1250000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (2053239753/625000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11458705959/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (32593004099/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1513729799/1250000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11458705959/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (41/64) (21/32) (14201/1024) (2959967/16777216) (1513729799/1250000000) (11458705959/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp130 rp131 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6370328081/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3162193677/5000000000) := imul_px (-6370328081/10000000000) (-3162193677/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-158676797/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-601842381/5000000000) := imul_px (-158676797/1250000000) (-601842381/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3629671919/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1837806323/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-158676797/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-601842381/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4515373449/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4443579191/10000000000) := imul_px (-4515373449/10000000000) (-4443579191/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2203700101/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (572323097/2500000000) := imul_nn (2203700101/10000000000) (572323097/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-88570153/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-153593309/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (37371429/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (542803813/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp136 rp137 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3840385443/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3911781273/10000000000) := imul_nn (3840385443/10000000000) (3911781273/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1525134787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (807212913/5000000000) := imul_nn (1525134787/10000000000) (807212913/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2954683913/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (392976841/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (76856891/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (675008363/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp139 rp140 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3461554613/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3392479001/10000000000) := imul_px (-3461554613/10000000000) (-3392479001/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-313544927/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1165846189/10000000000) := imul_px (-313544927/2500000000) (-1165846189/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-5068707/100000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-248664273/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (301310201/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1534187263/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp142 rp143 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3088725131/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3153365589/10000000000) := imul_nn (3088725131/10000000000) (3153365589/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-91546189/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-828995707/10000000000) := imul_px (-91546189/1000000000) (-828995707/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2581854431/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (726175329/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (144889457/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (176297889/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp145 rp146 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-224850047/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-203416223/2500000000) := imul_px (-224850047/2500000000) (-203416223/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2781203573/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (88947571/312500000) := imul_nn (2781203573/10000000000) (88947571/312500000) hp7 hs7 (by norm_num)
  have hS7 : (1682454243/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (261379553/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3070982487/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (887878457/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2304696791/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2226482527/10000000000) := imul_px (-2304696791/10000000000) (-2226482527/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-760270697/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1433215707/10000000000) := imul_px (-760270697/5000000000) (-1433215707/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-155560637/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-135446103/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1550441093/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2118298121/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp151 rp152 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (291729333/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (385916131/2500000000) := imul_nn (291729333/2000000000) (385916131/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-128299261/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1973957367/10000000000) := imul_px (-128299261/625000000) (-1973957367/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (836404117/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1408218421/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-502347083/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (72170377/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt153.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (397834927/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3222469/15625000) := imul_nn (397834927/2000000000) (3222469/15625000) hp10 hc10 (by norm_num)
  have hi10 : (575009889/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1233690521/10000000000) := imul_nn (575009889/5000000000) (1233690521/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (11037417/39062500) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3470598581/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (129534539/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (55121251/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp157 rp158 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-164933463/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-115994159/2000000000) := imul_px (-164933463/2500000000) (-115994159/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (261877441/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (16835541/78125000) := imul_nn (261877441/1250000000) (16835541/78125000) hp11 hs11 (by norm_num)
  have hS11 : (21658449/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1445313893/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2742692223/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3532980523/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp160 rp161 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2111980207/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2065645941/10000000000) := imul_px (-2111980207/10000000000) (-2065645941/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (132021319/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (101927907/5000000000) := imul_nn (132021319/10000000000) (101927907/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (53864693/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (164996369/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1437356771/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3736836337/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt162.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-532238849/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-985151749/10000000000) := imul_px (-532238849/5000000000) (-985151749/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1744063841/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1674408497/10000000000) := imul_px (-1744063841/10000000000) (-1674408497/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-202122601/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-10010619/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1130649701/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6445087/31250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (426468403/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (930451561/10000000000) := imul_nn (426468403/5000000000) (930451561/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1713311931/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1647109981/10000000000) := imul_px (-1713311931/10000000000) (-1647109981/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-157676199/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (770281657/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-58266223/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (415317859/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp169 rp170 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt168.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt168.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt168.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt168.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1783494377/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (73208001/400000000) := imul_nn (1783494377/10000000000) (73208001/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-131562017/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-193357999/10000000000) := imul_px (-131562017/5000000000) (-193357999/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (812909089/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1300240841/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-105723283/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (11097993/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-975180631/10000000000) (-37311257/625000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5870326587/5000000000) (3081101983/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (5350483131/2000000000) (219624003/80000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (280731637/200000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (14968561123/5000000000) := iadd (280731637/200000000) (14968561123/5000000000) (iadd (-2543166761/2000000000) (2484121871/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5636778307/2500000000) (18049095151/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-20808737/2500000000) (317169849/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-394686051/1000000000) (-580073997/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (6282578341/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (125400893/31250000) := isub (6282578341/2500000000) (125400893/31250000) (isub (22229943379/10000000000) (144725701/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-68632501/1000000000) (-654876841/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-3652516193/10000000000) (-670380113/2500000000) hT hi15 (by norm_num)
  have hY := iadd (-4338841203/10000000000) (-3336397293/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1545862039/625000000) (6351410707/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (887483/125000000) (98671513/10000000000) hM hi15 (by norm_num)
  have hYI := isub (24635121111/10000000000) (6333661047/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-482322793603/2500000000) (-1925554666519/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8667602539/2500000000) (2304520607/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-70619775113/2000000000) (-171710796017/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-485099807/5000000000) (-670380113/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-354069075179/10000000000) (-344091972147/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1545862039/2500000000) (6748373877/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (2327008733/625000000) (25382143829/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-22290419751/5000000000) (-30483765851/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6868865039/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (30194920781/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12215319939/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27641370951/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6868865039/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12215319939/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (81/128) (28429/2048) (771975/4194304) (6868865039/5000000000) (12215319939/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp171 rp172 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1583981181/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6290231919/10000000000) := imul_px (-1583981181/2500000000) (-6290231919/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-157819853/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-149648019/1250000000) := imul_px (-157819853/1250000000) (-149648019/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (916018819/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3709768081/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-157819853/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-149648019/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4476784321/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2202801887/5000000000) := imul_px (-4476784321/10000000000) (-2202801887/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (546216747/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2269727717/10000000000) := imul_nn (546216747/2500000000) (2269727717/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-162541809/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-695835693/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (230577041/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (214508713/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp175 rp176 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3799016601/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1934821833/5000000000) := imul_nn (3799016601/10000000000) (1934821833/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1508705951/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1597035273/10000000000) := imul_nn (1508705951/10000000000) (1597035273/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (746576889/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3173807973/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (486202823/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1334789419/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp177 rp178 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1709151109/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-670018053/2000000000) := imul_px (-1709151109/5000000000) (-670018053/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-619254317/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1151279041/10000000000) := imul_px (-619254317/5000000000) (-1151279041/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-215997331/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-44070573/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1192505481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1518299797/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp179 rp180 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3045789611/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3109532079/10000000000) := imul_nn (3045789611/10000000000) (3109532079/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-225684117/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-163494413/2000000000) := imul_px (-225684117/2500000000) (-163494413/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2613794949/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2933249787/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (289769013/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (175206933/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp181 rp182 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-885830581/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-160277733/2000000000) := imul_px (-885830581/10000000000) (-160277733/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2739241967/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2803378681/10000000000) := imul_nn (2739241967/10000000000) (2803378681/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (107997773/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1065930561/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (151450549/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3504206413/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2267558501/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1095301859/5000000000) := imul_px (-2267558501/10000000000) (-1095301859/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-748019561/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1410120051/10000000000) := imul_px (-748019561/5000000000) (-1410120051/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-539594133/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14685649/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (766485929/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1047043181/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp185 rp186 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (358455413/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (758696093/5000000000) := imul_nn (358455413/2500000000) (758696093/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2017850827/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1940362173/10000000000) := imul_px (-2017850827/10000000000) (-1940362173/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (894227519/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (145864959/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-484878969/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (153724189/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt153.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (488427807/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1012805977/5000000000) := imul_nn (488427807/2500000000) (1012805977/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1129516993/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1211696231/10000000000) := imul_nn (1129516993/10000000000) (1211696231/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2847938747/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (435532693/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80579753/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (68271021/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp189 rp190 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-129497941/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-71150889/1250000000) := imul_px (-129497941/2000000000) (-71150889/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2056138039/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1057477533/5000000000) := imul_nn (2056138039/10000000000) (1057477533/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1100224521/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (91095451/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2700776063/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1740187743/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp191 rp192 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2071375191/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-63310361/312500000) := imul_px (-2071375191/10000000000) (-63310361/312500000) hp12 hc12 (by norm_num)
  have hi12 : (129483059/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (99968237/5000000000) := imul_nn (129483059/10000000000) (99968237/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (129073851/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2778509/31250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1415129561/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (92007799/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt162.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-32604979/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-482803543/5000000000) := imul_px (-32604979/312500000) (-482803543/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-427365759/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1641189503/10000000000) := imul_px (-427365759/2500000000) (-1641189503/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-914285477/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-38242103/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (560398043/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2039122457/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (835531399/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (3645857/40000000) := imul_nn (835531399/10000000000) (3645857/40000000) hp14 hc14 (by norm_num)
  have hi14 : (-104896821/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1613498323/10000000000) := imul_px (-104896821/625000000) (-1613498323/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-39377039/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (208745011/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-11151061/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (212812067/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-61318847/2000000000) (14458757/5000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-1934896931/2500000000) (236329463/400000000) hT hI14 (by norm_num)
  have e3 := icmul (5848719793/5000000000) (25520999/20000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (3651257627/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (18697653589/10000000000) := iadd (3651257627/10000000000) (18697653589/10000000000) (iadd (-8046181959/10000000000) (5937154089/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1093212737/10000000000) (11590648277/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-78141931/5000000000) (204726511/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-734277747/312500000) (-11294488261/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (10645518637/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (35243820043/10000000000) := isub (10645518637/5000000000) (35243820043/10000000000) (isub (-81121203/625000000) (11746932139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-8366957/250000000) (-37533637/1250000000) hM hr14 (by norm_num)
  have u2 := imul_px (-11648873923/5000000000) (-22376259457/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-11816213063/5000000000) (-22676528553/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (289682163/250000000) (12652352131/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (579850959/10000000000) (77033603/1250000000) hM hi14 (by norm_num)
  have hYI := isub (342844303/312500000) (3018125293/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929270422459/10000000000) (-385106782913/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (36837310791/10000000000) (9760322571/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-87923050933/5000000000) (-32176880909/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3276245791/5000000000) (-2971846959/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-22799824181/1250000000) (-166828098463/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1538936491/5000000000) (3558474037/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (310684574203/10000000000) (64759786933/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-320721061683/10000000000) (-153563050083/5000000000) g3 g4 (by norm_num)
  have hPR2 : (13903815989/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (29520842257/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13345732749/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (27930179647/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13903815989/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13345732749/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (81/128) (41/64) (28429/2048) (1579087/8388608) (13903815989/10000000000) (13345732749/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp130 rp131 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt197.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt197.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6358802803/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6312426233/10000000000) := imul_px (-6358802803/10000000000) (-6312426233/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-664118281/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-631263303/5000000000) := imul_px (-664118281/5000000000) (-631263303/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3641197197/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3687573767/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-664118281/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-631263303/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp133 rp134 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt198.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4546444499/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4475220941/10000000000) := imul_px (-4546444499/10000000000) (-4475220941/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (26749849/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2225702757/10000000000) := imul_nn (26749849/125000000) (2225702757/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-452623651/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-393823587/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (405875679/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (963176151/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp136 rp137 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt199.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (381021417/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3882383699/10000000000) := imul_nn (381021417/1000000000) (3882383699/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (399234929/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (842951739/5000000000) := imul_nn (399234929/2500000000) (842951739/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (726241717/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (123789461/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1204345537/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2649079629/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp139 rp140 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt200.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3435617141/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3364862167/10000000000) := imul_px (-3435617141/10000000000) (-3364862167/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-332073383/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-309603819/2500000000) := imul_px (-332073383/2500000000) (-309603819/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-530650273/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-135062821/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (540198771/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1410664353/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp142 rp143 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt201.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt201.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (310899807/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3172234887/10000000000) := imul_nn (310899807/1000000000) (3172234887/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-841926121/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-151154989/2000000000) := imul_px (-841926121/10000000000) (-151154989/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2578347797/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (580421849/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (238471421/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10232647/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp145 rp146 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-486186277/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-27679073/312500000) := imul_px (-486186277/5000000000) (-27679073/312500000) hp7 hc7 (by norm_num)
  have hi7 : (2757284821/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2824056443/10000000000) := imul_nn (2757284821/10000000000) (2824056443/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1605975243/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2016378909/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1497878121/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3478945851/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-282986931/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2184861777/10000000000) := imul_px (-282986931/1250000000) (-2184861777/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-790845329/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-747413463/5000000000) := imul_px (-790845329/5000000000) (-747413463/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-131584041/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-42120717/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (88379099/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (79364757/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp151 rp152 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt204.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt204.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1517211117/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (800871623/5000000000) := imul_nn (1517211117/10000000000) (800871623/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2008364489/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1928737129/10000000000) := imul_px (-2008364489/10000000000) (-1928737129/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (26852841/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (716630189/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-118859781/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (13845449/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt205.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1951485331/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (253261763/1250000000) := imul_nn (1951485331/10000000000) (253261763/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (242126677/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1294601937/10000000000) := imul_nn (242126677/2000000000) (1294601937/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2810776243/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1729677241/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (7704181/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1349983733/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp157 rp158 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-14520273/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-20183207/312500000) := imul_px (-14520273/200000000) (-20183207/312500000) hp11 hc11 (by norm_num)
  have hi11 : (1036901519/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2135397107/10000000000) := imul_nn (1036901519/5000000000) (2135397107/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2084762593/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1406745929/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1345068759/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (87134521/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp160 rp161 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt207.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1057629199/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-258884197/1250000000) := imul_px (-1057629199/5000000000) (-258884197/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (64112289/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (134944393/10000000000) := imul_nn (64112289/10000000000) (134944393/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-6099161/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (371209141/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2754249807/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3620325233/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt208.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1006102603/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-115904219/1250000000) := imul_px (-1006102603/10000000000) (-115904219/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1776814801/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-427180263/2500000000) := imul_px (-1776814801/10000000000) (-427180263/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-129574801/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-18481547/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (488717503/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1911604181/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt209.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (911306561/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (989073547/10000000000) := imul_nn (911306561/10000000000) (989073547/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-840847123/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1614009151/10000000000) := imul_px (-840847123/5000000000) (-1614009151/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-125291847/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (804258077/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-17606481/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (29759503/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp169 rp170 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt210.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt210.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1791551929/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (459016851/2500000000) := imul_nn (1791551929/10000000000) (459016851/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-49481011/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-129491007/10000000000) := imul_px (-49481011/2500000000) (-129491007/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (833130041/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2640325481/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-225545821/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (168104023/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-123765257/1250000000) (-611829873/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-12535413833/10000000000) (2335726601/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (5374655787/2000000000) (1377050553/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (6673871523/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (7316226947/2500000000) := iadd (6673871523/5000000000) (7316226947/2500000000) (iadd (-13525535889/10000000000) (215487091/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23129935483/10000000000) (18343042453/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-63039009/10000000000) (84579683/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-148443033/500000000) (-388473021/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (772936933/312500000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (1588719383/400000000) := isub (772936933/312500000) (1588719383/400000000) (isub (22791616751/10000000000) (7349824783/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-688525277/10000000000) (-657835473/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-550012363/2000000000) (-898754843/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-859646773/2500000000) (-2455345159/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2486915517/1000000000) (12755647961/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (47547479/10000000000) (74221517/10000000000) hM hi15 (by norm_num)
  have hYI := isub (24794933653/10000000000) (25463748443/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-241619129181/1250000000) (-1929213049411/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1735168457/500000000) (36907348633/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-177451602909/5000000000) (-86407134003/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-73048517/1000000000) (-449377421/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-88908422747/2500000000) (-346077913433/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (777161099/1250000000) (338821899/500000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (780674189/312500000) (61212461/16000000) hw hi15 (by norm_num)
  have hZI := isub (-32040499333/10000000000) (-4551284017/2500000000) g3 g4 (by norm_num)
  have hPR2 : (12599672897/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (1453077313/500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11824104859/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (5443875621/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12599672897/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11824104859/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (81/128) (3557/256) (771975/4194304) (12599672897/10000000000) (11824104859/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp171 rp172 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (9852740598056104503/1024000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (437601/131072) (438815/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6847/2048) (607/131072) (by norm_num) hx2
  have hc2r : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957590989/2000000000) := cos_encl2 _ (6847/2048) (isub (-2451653103/2500000000) (-1957590989/2000000000) (imul_py (-9797336209/10000000000) (-2449307787/2500000000) pt197.1 hd2.1 (by norm_num)) (imul_nx (-9276203/10000000000) (9276203/10000000000) pt197.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957655121/10000000000) := sin_encl2 _ (6847/2048) (iadd (-512105091/2500000000) (-1957655121/10000000000) (imul_py (-2003048483/10000000000) (-1001513501/5000000000) pt197.2 hd2.1 (by norm_num)) (imul_nx (-45371881/10000000000) (45371881/10000000000) pt197.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451653103/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957590989/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-512105091/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957655121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6324461689/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1255667079/2000000000) := imul_px (-6324461689/10000000000) (-1255667079/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1321063337/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-251141643/2000000000) := imul_px (-1321063337/10000000000) (-251141643/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3675538311/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (744332921/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1321063337/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-251141643/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp173 rp174 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (15616224377259601681/1024000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1406927/524288) (1414705/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5511/2048) (3889/524288) (by norm_num) hx3
  have hc3r : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4484488641/5000000000) := cos_encl2 _ (5511/2048) (isub (-9033843731/10000000000) (-4484488641/5000000000) (imul_py (-1125191791/1250000000) (-1800257337/2000000000) pt198.1 hd3.1 (by norm_num)) (imul_px (-32309403/10000000000) (32309403/10000000000) pt198.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2211250011/5000000000) := sin_encl2 _ (5511/2048) (iadd (536104901/1250000000) (2211250011/5000000000) (imul_nn (4355609699/10000000000) (4355729531/10000000000) pt198.2 hd3.1 (by norm_num)) (imul_nx (-66770491/10000000000) (66770491/10000000000) pt198.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9033843731/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4484488641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (536104901/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2211250011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-563448729/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-443697511/1000000000) := imul_px (-563448729/1250000000) (-443697511/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2121699299/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2206681533/10000000000) := imul_nn (2121699299/10000000000) (2206681533/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-832051521/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-143062101/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (400317981/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (475486659/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp175 rp176 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (19705481196125428491/1024000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (206609/524288) (216303/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (413/1024) (4847/524288) (by norm_num) hx4
  have hc4r : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9233913227/10000000000) := cos_encl2 _ (413/1024) (isub (2290238073/2500000000) (9233913227/10000000000) (imul_nn (1149654529/1250000000) (9197629287/10000000000) pt199.1 hd4.1 (by norm_num)) (imul_px (-1814197/500000000) (1814197/500000000) pt199.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2004887671/5000000000) := sin_encl2 _ (413/1024) (iadd (767908989/2000000000) (2004887671/5000000000) (imul_nn (1962288141/5000000000) (784948801/2000000000) pt199.2 hd4.1 (by norm_num)) (imul_px (-85031337/10000000000) (85031337/10000000000) pt199.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2290238073/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9233913227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (767908989/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2004887671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1884585167/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1920281381/5000000000) := imul_nn (1884585167/5000000000) (1920281381/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (789868697/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (166774297/1000000000) := imul_nn (789868697/5000000000) (166774297/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2937118813/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3125252257/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (595093339/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (20458721/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp177 rp178 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (45754710412562504643/2048000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3683935/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7173/2048) (11359/1048576) (by norm_num) hx5
  have hc5r : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4658589409/5000000000) := cos_encl2 _ (7173/2048) (isub (-4697111041/5000000000) (-4658589409/5000000000) (imul_py (-935597493/1000000000) (-935542597/1000000000) pt200.1 hd5.1 (by norm_num)) (imul_nx (-2390447/625000000) (2390447/625000000) pt200.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-342912607/1000000000) := sin_encl2 _ (7173/2048) (iadd (-3632035793/10000000000) (-342912607/1000000000) (imul_py (-3530684513/10000000000) (-70609547/200000000) pt200.2 hd5.1 (by norm_num)) (imul_nx (-1266891/125000000) (1266891/125000000) pt200.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4697111041/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4658589409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3632035793/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-342912607/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-848172209/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3322818501/10000000000) := imul_px (-848172209/2500000000) (-3322818501/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1311696401/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1222941383/10000000000) := imul_px (-1311696401/10000000000) (-1222941383/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-455570023/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-49391561/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (213735391/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (279154981/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp179 rp180 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (50937929950657822909/2048000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3157395/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6179/1024) (6253/524288) (by norm_num) hx6
  have hc6r : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860485823/5000000000) := cos_encl2 _ (6179/1024) (isub (9661498189/10000000000) (4860485823/5000000000) (imul_nn (302840321/312500000) (9691579563/10000000000) pt201.1 hd6.1 (by norm_num)) (imul_nx (-29392083/10000000000) (29392083/10000000000) pt201.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348640333/10000000000) := sin_encl2 _ (6179/1024) (iadd (-515998357/2000000000) (-2348640333/10000000000) (imul_py (-2464403697/10000000000) (-2464228421/10000000000) pt201.2 hd6.1 (by norm_num)) (imul_px (-14448511/1250000000) (14448511/1250000000) pt201.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9661498189/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860485823/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-515998357/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2348640333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1532890371/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3128139083/10000000000) := imul_nn (1532890371/5000000000) (3128139083/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-830222887/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5962153/80000000) := imul_px (-830222887/10000000000) (-5962153/80000000) hp6 hs6 (by norm_num)
  have hS6 : (2610210719/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2930572839/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (59613517/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32525289/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp181 rp182 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (55320279627466940591/2048000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (998805/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3875/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37931529/125000000) := cos_encl2 _ (3875/2048) (isub (-3281094659/10000000000) (-37931529/125000000) (imul_py (-3157941493/10000000000) (-1578837743/5000000000) pt202.1 hd7.1 (by norm_num)) (imul_px (-61576583/5000000000) (61576583/5000000000) pt202.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1905853159/2000000000) := sin_encl2 _ (3875/2048) (iadd (2361622377/2500000000) (1905853159/2000000000) (imul_nn (4743739017/5000000000) (9488277269/10000000000) pt202.2 hd7.1 (by norm_num)) (imul_nx (-20494263/5000000000) (20494263/5000000000) pt202.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3281094659/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-37931529/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361622377/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1905853159/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-29928187/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-872366817/10000000000) := imul_px (-29928187/312500000) (-872366817/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (678921023/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390724393/5000000000) := imul_nn (678921023/2500000000) (1390724393/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (330501747/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1029103011/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (36926727/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1715977283/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp183 rp184 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (59116443588389476529/2048000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1971563/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7673/2048) (7275/524288) (by norm_num) hx8
  have hc8r : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4072684779/5000000000) := cos_encl2 _ (7673/2048) (isub (-4152000693/5000000000) (-4072684779/5000000000) (imul_py (-514067587/625000000) (-514018097/625000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-39459997/5000000000) (39459997/5000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114570987/2000000000) := sin_encl2 _ (7673/2048) (iadd (-2900832153/5000000000) (-1114570987/2000000000) (imul_py (-2843766697/5000000000) (-5686985847/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-3566591/312500000) (3566591/312500000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4152000693/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4072684779/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2900832153/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1114570987/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2227414639/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-537413417/2500000000) := imul_px (-2227414639/10000000000) (-537413417/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1556203017/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1436268/9765625) := imul_px (-1556203017/10000000000) (-1436268/9765625) hp8 hs8 (by norm_num)
  have hS8 : (-35931619/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-45723823/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1397935143/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (980608067/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp185 rp186 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (15616224377266197209/512000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5659117/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11023/2048) (15341/1048576) (by norm_num) hx9
  have hc9r : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3162016863/5000000000) := cos_encl2 _ (11023/2048) (isub (1523501553/2500000000) (3162016863/5000000000) (imul_nn (388042981/625000000) (3104676121/5000000000) pt204.1 hd9.1 (by norm_num)) (imul_nx (-28670371/2500000000) (28670371/2500000000) pt204.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7746935093/10000000000) := sin_encl2 _ (11023/2048) (iadd (-19823659/25000000) (-7746935093/10000000000) (imul_py (-1959654701/2500000000) (-7837779889/10000000000) pt204.2 hd9.1 (by norm_num)) (imul_px (-22711199/2500000000) (22711199/2500000000) pt204.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1523501553/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3162016863/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-19823659/25000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7746935093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1491389383/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1574482439/10000000000) := imul_nn (1491389383/10000000000) (1574482439/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-246772901/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1895911547/10000000000) := imul_px (-246772901/1250000000) (-1895911547/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (916483479/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1483034793/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-115249613/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (65304587/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp187 rp188 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (6546019160870112419/204800000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (286577/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1151/2048) (8079/524288) (by norm_num) hx10
  have hc10r : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (133499429/156250000) := cos_encl2 _ (1151/2048) (isub (261835247/312500000) (133499429/156250000) (imul_nn (8460843359/10000000000) (8461848001/10000000000) pt205.1 hd10.1 (by norm_num)) (imul_px (-16423091/2000000000) (16423091/2000000000) pt205.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (27296441/50000000) := sin_encl2 _ (1151/2048) (iadd (5197870341/10000000000) (27296441/50000000) (imul_nn (5328262931/10000000000) (532889561/1000000000) pt205.2 hd10.1 (by norm_num)) (imul_px (-13039259/1000000000) (13039259/1000000000) pt205.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (261835247/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (133499429/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5197870341/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (27296441/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1916693857/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (248746601/1250000000) := imul_nn (1916693857/10000000000) (248746601/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (74315623/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (317880429/2500000000) := imul_nn (74315623/625000000) (317880429/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (354147167/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3473007601/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (612801903/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1336826303/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp189 rp190 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (34084882355179125593/1024000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960599/1048576) (1994089/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1931/1024) (16745/1048576) (by norm_num) hx11
  have hc11r : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1472708497/5000000000) := cos_encl2 _ (1931/1024) (isub (-649897587/2000000000) (-1472708497/5000000000) (imul_py (-1548824977/5000000000) (-123890199/400000000) pt206.1 hd11.1 (by norm_num)) (imul_px (-151837981/10000000000) (151837981/10000000000) pt206.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9557598737/10000000000) := sin_encl2 _ (1931/1024) (iadd (4728725953/5000000000) (9557598737/10000000000) (imul_nn (1901383827/2000000000) (2377032877/2500000000) pt206.2 hd11.1 (by norm_num)) (imul_nx (-49467229/10000000000) (49467229/10000000000) pt206.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-649897587/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1472708497/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4728725953/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9557598737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-712539401/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-633876053/10000000000) := imul_px (-712539401/10000000000) (-633876053/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1017657653/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1047882899/5000000000) := imul_nn (1017657653/5000000000) (1047882899/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (424127587/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (709782887/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2648117209/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3432592101/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp191 rp192 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (70643411146796414027/2048000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227289/1048576) (3261799/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6337/2048) (17255/1048576) (by norm_num) hx12
  have hc12r : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9979647929/10000000000) := cos_encl2 _ (6337/2048) (isub (-9996579471/10000000000) (-9979647929/10000000000) (imul_py (-9988789913/10000000000) (-9987437487/10000000000) pt207.1 hd12.1 (by norm_num)) (imul_px (-3894779/5000000000) (3894779/5000000000) pt207.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (637738797/10000000000) := sin_encl2 _ (6337/2048) (iadd (154465317/5000000000) (637738797/10000000000) (imul_nn (473302669/10000000000) (236683381/5000000000) pt207.2 hd12.1 (by norm_num)) (imul_nx (-32874407/2000000000) (32874407/2000000000) pt207.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9996579471/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9979647929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (154465317/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (637738797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-414918071/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-507813709/2500000000) := imul_px (-414918071/2000000000) (-507813709/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (62879657/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (132349947/10000000000) := imul_nn (62879657/10000000000) (132349947/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (2302379/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (100984589/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1355498433/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (111404439/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp193 rp194 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (72918945283247368971/2048000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4392509/1048576) (4428227/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4307/1024) (17859/1048576) (by norm_num) hx13
  have hc13r : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2350048667/5000000000) := cos_encl2 _ (4307/1024) (isub (-4998694231/10000000000) (-2350048667/5000000000) (imul_py (-1212436871/2500000000) (-4849044081/10000000000) pt208.1 hd13.1 (by norm_num)) (imul_nx (-148946747/10000000000) (148946747/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2165353461/2500000000) := sin_encl2 _ (4307/1024) (iadd (-1765576169/2000000000) (-2165353461/2500000000) (imul_py (-2186320387/2500000000) (-8744013141/10000000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-82599297/10000000000) (82599297/10000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4998694231/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2350048667/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765576169/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2165353461/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-986142347/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-454419069/5000000000) := imul_px (-986142347/10000000000) (-454419069/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1741564243/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1674821323/10000000000) := imul_px (-1741564243/10000000000) (-1674821323/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-940094767/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-50480713/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (969432623/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (75604829/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp195 rp196 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (937822010295068791/25600000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5508129/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5361/1024) (18465/1048576) (by norm_num) hx14
  have hc14r : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2573524477/5000000000) := cos_encl2 _ (5361/1024) (isub (2420577719/5000000000) (2573524477/5000000000) (imul_nn (998743/2000000) (312155587/625000000) pt209.1 hd14.1 (by norm_num)) (imul_nx (-76279781/5000000000) (76279781/5000000000) pt209.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8574139053/10000000000) := sin_encl2 _ (5361/1024) (iadd (-1750276839/2000000000) (-8574139053/10000000000) (imul_py (-8663433253/10000000000) (-1732417999/2000000000) pt209.2 hd14.1 (by norm_num)) (imul_px (-43975471/5000000000) (43975471/5000000000) pt209.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420577719/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2573524477/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1750276839/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8574139053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (178542007/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (968889963/10000000000) := imul_nn (178542007/2000000000) (968889963/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1647376659/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1581072963/10000000000) := imul_px (-1647376659/10000000000) (-1581072963/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-11846183/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (867928537/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-169486009/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (154523881/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp211 rp212 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (76987159167108033259/2048000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6512981/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3171/512) (18773/1048576) (by norm_num) hx15
  have hc15r : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9975743843/10000000000) := cos_encl2 _ (3171/512) (isub (9942027229/10000000000) (9975743843/10000000000) (imul_nn (9958087443/10000000000) (9959683629/10000000000) pt210.1 hd15.1 (by norm_num)) (imul_nx (-8030107/5000000000) (8030107/5000000000) pt210.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-179649149/2500000000) := sin_encl2 _ (3171/512) (iadd (-1075363329/10000000000) (-179649149/2500000000) (imul_py (-448525923/5000000000) (-896908079/10000000000) pt210.2 hd15.1 (by norm_num)) (imul_px (-178311483/10000000000) (178311483/10000000000) pt210.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942027229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9975743843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1075363329/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-179649149/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (350809369/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1797630633/10000000000) := imul_nn (350809369/2000000000) (1797630633/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-48445161/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-126780189/10000000000) := imul_px (-48445161/2500000000) (-126780189/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1706662113/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (266555917/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-21793117/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (182267573/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-122345001/1250000000) (-38333231/625000000) hM hS15 (by norm_num)
  have e2 := imul_px (-757012863/625000000) (2532522489/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1052428107/400000000) (5392891899/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (13219736859/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1805228143/625000000) := iadd (13219736859/10000000000) (1805228143/625000000) (iadd (-1636370727/1250000000) (1919190793/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11845385061/5000000000) (37036695187/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-535411/80000000) (160043203/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-145335483/500000000) (-380340567/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (25272386551/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (20005165611/5000000000) := isub (25272386551/10000000000) (20005165611/5000000000) (isub (5842670929/2500000000) (18551810781/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-660067499/10000000000) (-78795073/1250000000) hM hr15 (by norm_num)
  have u2 := imul_px (-1346245607/5000000000) (-1759879879/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-3352558713/10000000000) (-2390240463/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1217426703/500000000) (24977235007/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (4556163/1000000000) (71153831/10000000000) hM hi15 (by norm_num)
  have hYI := isub (24277380229/10000000000) (24931673377/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-386586456299/2000000000) (-1929192297457/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (36872329711/10000000000) (39078369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-347469828073/10000000000) (-13535574651/400000000) hw hr15 (by norm_num)
  have g2 := imul_px (-378631577/5000000000) (-116867023/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-348227091227/10000000000) (-338856834367/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6467579359/10000000000) (3512423673/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (3057292051/1250000000) (4682060779/1250000000) hw hi15 (by norm_num)
  have hZI := isub (-30988906873/10000000000) (-8716744531/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6240131069/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (28677391677/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3158597317/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27774788391/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6240131069/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3158597317/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (81/128) (41/64) (3557/256) (3023257/16777216) (6240131069/5000000000) (3158597317/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (4921691555559278907/512000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3491061/1048576) (3500811/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1707/512) (4875/1048576) (by norm_num) hx2
  have hc2r : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9806501683/10000000000) := cos_encl2 _ (1707/512) (isub (-38376511/39062500) (-9806501683/10000000000) (imul_py (-981549729/1000000000) (-9815391209/10000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-4444763/5000000000) (4444763/5000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-933207913/5000000000) := sin_encl2 _ (1707/512) (iadd (-489426043/2500000000) (-933207913/5000000000) (imul_py (-478017583/2500000000) (-956024833/5000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-570423/125000000) (570423/125000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-38376511/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9806501683/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-489426043/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-933207913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1260341399/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6222473997/10000000000) := imul_px (-1260341399/2000000000) (-6222473997/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1255740263/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1184288171/10000000000) := imul_px (-1255740263/10000000000) (-1184288171/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (739658601/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3777526003/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1255740263/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1184288171/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp103 rp104 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (7800696555681297389/512000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1407269/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2741/1024) (3877/524288) (by norm_num) hx3
  have hc3r : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1113195341/1250000000) := cos_encl2 _ (2741/1024) (isub (-2243026289/2500000000) (-1113195341/1250000000) (imul_py (-1787791229/2000000000) (-8938711739/10000000000) pt132.1 hd3.1 (by norm_num)) (imul_px (-33149011/10000000000) (33149011/10000000000) pt132.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274426719/5000000000) := sin_encl2 _ (2741/1024) (iadd (1104131863/2500000000) (2274426719/5000000000) (imul_nn (2241314581/5000000000) (280171983/625000000) pt132.2 hd3.1 (by norm_num)) (imul_nx (-6610171/1000000000) (6610171/1000000000) pt132.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2243026289/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1113195341/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1104131863/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274426719/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-138703911/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4330623267/10000000000) := imul_px (-138703911/312500000) (-4330623267/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1073840987/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (450066067/2000000000) := imul_nn (1073840987/5000000000) (450066067/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-740232147/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-34568579/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (891941711/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (266510541/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (9843383111125161279/512000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (393687/1048576) (413225/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (197/512) (9769/1048576) (by norm_num) hx4
  have hc4r : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (930383281/1000000000) := cos_encl2 _ (197/512) (isub (2308373379/2500000000) (930383281/1000000000) (imul_nn (9268462037/10000000000) (9268864289/10000000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-34968521/10000000000) (34968521/10000000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (191988597/500000000) := sin_encl2 _ (197/512) (iadd (3666903329/10000000000) (191988597/500000000) (imul_nn (938314047/2500000000) (3753419081/10000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-86352859/10000000000) (86352859/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2308373379/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (930383281/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3666903329/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (191988597/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (743522377/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3827959683/10000000000) := imul_nn (743522377/2000000000) (3827959683/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1476377643/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (789915967/5000000000) := imul_nn (1476377643/10000000000) (789915967/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1488689869/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3274862419/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1184159677/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1322937049/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp107 rp108 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (22855627794463404567/1024000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454859/131072) (457653/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7129/2048) (1397/131072) (by norm_num) hx5
  have hc5r : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-939364881/1000000000) := cos_encl2 _ (7129/2048) (isub (-946514453/1000000000) (-939364881/1000000000) (imul_py (-942966447/1000000000) (-942912887/1000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-1774003/500000000) (1774003/500000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-645636991/2000000000) := sin_encl2 _ (7129/2048) (iadd (-214336359/625000000) (-645636991/2000000000) (imul_py (-3328877889/10000000000) (-332868881/1000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-20100771/2000000000) (20100771/2000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-946514453/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-939364881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-214336359/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-645636991/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3375590859/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3266893967/10000000000) := imul_px (-3375590859/10000000000) (-3266893967/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-305758397/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1122688123/10000000000) := imul_px (-305758397/2500000000) (-1122688123/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-398211121/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1992113/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (572642883/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (60927439/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (25444776222494345321/1024000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (394699/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6155/1024) (779/65536) (by norm_num) hx6
  have hc6r : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9663148717/10000000000) := cos_encl2 _ (6155/1024) (isub (119981227/125000000) (9663148717/10000000000) (imul_nn (4815241619/5000000000) (9631163639/10000000000) pt141.1 hd6.1 (by norm_num)) (imul_nx (-15992539/5000000000) (15992539/5000000000) pt141.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-644045151/2500000000) := sin_encl2 _ (6155/1024) (iadd (-1402667109/5000000000) (-644045151/2500000000) (imul_py (-134542623/500000000) (-1345331181/5000000000) pt141.2 hd6.1 (by norm_num)) (imul_px (-57240879/5000000000) (57240879/5000000000) pt141.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (119981227/125000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9663148717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402667109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-644045151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1480850927/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3066307367/10000000000) := imul_nn (1480850927/5000000000) (3066307367/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-222546947/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-158980681/2000000000) := imul_px (-222546947/2500000000) (-158980681/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2563490733/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3074275819/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (127548989/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (72828257/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (60729/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1911/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393812639/5000000000) := cos_encl2 _ (1911/1024) (isub (-3034862657/10000000000) (-1393812639/5000000000) (imul_py (-363920657/1250000000) (-2911122679/10000000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-123497401/10000000000) (123497401/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (960439779/1000000000) := sin_encl2 _ (1911/1024) (iadd (381137417/400000000) (960439779/1000000000) (imul_nn (2391504513/2500000000) (9566815163/10000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-37582627/10000000000) (37582627/10000000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034862657/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1393812639/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (381137417/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (960439779/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-872465563/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-777389343/10000000000) := imul_px (-872465563/10000000000) (-777389343/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (106288377/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (55221651/200000000) := imul_nn (106288377/400000000) (55221651/200000000) hp7 hs7 (by norm_num)
  have hS7 : (169102517/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (574221619/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2912307403/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5452133/15625000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp113 rp114 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (122329/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7617/2048) (457/32768) (by norm_num) hx8
  have hc8r : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300535617/10000000000) := cos_encl2 _ (7617/2048) (isub (-8453661303/10000000000) (-8300535617/10000000000) (imul_py (-8377505829/10000000000) (-8376691091/10000000000) pt147.1 hd8.1 (by norm_num)) (imul_nx (-38077737/5000000000) (38077737/5000000000) pt147.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1068632507/2000000000) := sin_encl2 _ (7617/2048) (iadd (-5577367917/10000000000) (-1068632507/2000000000) (imul_py (-5460530753/10000000000) (-5459999699/10000000000) pt147.2 hd8.1 (by norm_num)) (imul_nx (-29209291/2500000000) (29209291/2500000000) pt147.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8453661303/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300535617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5577367917/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1068632507/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-223101781/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1060286141/5000000000) := imul_px (-223101781/1000000000) (-1060286141/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1471931121/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1365039907/10000000000) := imul_px (-1471931121/10000000000) (-1365039907/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1687477/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (88157097/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (720188141/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2124325213/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (7800696555684592021/256000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399417/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10963/2048) (3847/262144) (by norm_num) hx9
  have hc9r : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6094726191/10000000000) := cos_encl2 _ (10963/2048) (isub (5858777161/10000000000) (6094726191/10000000000) (imul_nn (597642987/1000000000) (2988536741/5000000000) pt150.1 hd9.1 (by norm_num)) (imul_nx (-117652709/10000000000) (117652709/10000000000) pt150.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982141497/2500000000) := sin_encl2 _ (10963/2048) (iadd (-8104858061/10000000000) (-1982141497/2500000000) (imul_py (-2004285917/2500000000) (-8016280381/10000000000) pt150.2 hd9.1 (by norm_num)) (imul_px (-87714393/10000000000) (87714393/10000000000) pt150.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5858777161/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6094726191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8104858061/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1982141497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (173178947/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1491567401/10000000000) := imul_nn (173178947/1250000000) (1491567401/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-991754321/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1874876851/10000000000) := imul_px (-991754321/5000000000) (-1874876851/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (105679867/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (333576319/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-13578309/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (124724181/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (3269901090559515511/102400000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (541497/1048576) (573639/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1089/2048) (16071/1048576) (by norm_num) hx10
  have hc10r : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8696980401/10000000000) := cos_encl2 _ (1089/2048) (isub (8540547423/10000000000) (8696980401/10000000000) (imul_nn (8618257741/10000000000) (8619270083/10000000000) pt153.1 hd10.1 (by norm_num)) (imul_px (-38855159/5000000000) (38855159/5000000000) pt153.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325151689/625000000) := sin_encl2 _ (1089/2048) (iadd (4937625023/10000000000) (325151689/625000000) (imul_nn (2534864133/5000000000) (5070323781/10000000000) pt153.2 hd10.1 (by norm_num)) (imul_px (-132103243/10000000000) (132103243/10000000000) pt153.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8540547423/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8696980401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4937625023/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (325151689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (471167617/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (994749491/5000000000) := imul_nn (471167617/2500000000) (994749491/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (43584073/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (595046947/5000000000) := imul_nn (43584073/400000000) (595046947/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (682527351/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3657380577/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (109293893/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (89971391/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp119 rp120 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (17026255384498180117/512000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (490343/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1899/1024) (4199/262144) (by norm_num) hx11
  have hc11r : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2644921339/10000000000) := cos_encl2 _ (1899/1024) (isub (-147641659/500000000) (-2644921339/10000000000) (imul_py (-2799056801/10000000000) (-1399348859/5000000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-153776379/10000000000) (153776379/10000000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9645110101/10000000000) := sin_encl2 _ (1899/1024) (iadd (9554208409/10000000000) (9645110101/10000000000) (imul_nn (479952173/500000000) (192005501/200000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-44835051/10000000000) (44835051/10000000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-147641659/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2644921339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554208409/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9645110101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-317736477/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-548275029/10000000000) := imul_px (-317736477/5000000000) (-548275029/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (9902627/50000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2075703647/10000000000) := imul_nn (9902627/50000000) (2075703647/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (41892729/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (777276387/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (505398973/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3515245903/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3193033/1048576) (3227447/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3135/1024) (17207/1048576) (by norm_num) hx12
  have hc12r : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990698879/2000000000) := cos_encl2 _ (3135/1024) (isub (-9981086949/10000000000) (-1990698879/2000000000) (imul_py (-4983980863/5000000000) (-4983309809/5000000000) pt159.1 hd12.1 (by norm_num)) (imul_px (-13125223/10000000000) (13125223/10000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (963409881/10000000000) := sin_encl2 _ (3135/1024) (iadd (159039049/2500000000) (963409881/10000000000) (imul_nn (99966149/1250000000) (159967377/2000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-40893249/2500000000) (40893249/2500000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9981086949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1990698879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (159039049/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (963409881/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2031550709/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1948778577/10000000000) := imul_px (-2031550709/10000000000) (-1948778577/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (124551993/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (98046237/5000000000) := imul_nn (124551993/10000000000) (98046237/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (63085741/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1160326971/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1325773429/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3711338377/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp123 rp124 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (36424845825297966399/1024000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4357051/1048576) (4393029/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8545/2048) (17989/1048576) (by norm_num) hx13
  have hc13r : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496840251/5000000000) := cos_encl2 _ (8545/2048) (isub (-5288723549/10000000000) (-2496840251/5000000000) (imul_py (-5141580339/10000000000) (-160650741/312500000) pt162.1 hd13.1 (by norm_num)) (imul_nx (-14714321/1000000000) (14714321/1000000000) pt162.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4243742687/5000000000) := sin_encl2 _ (8545/2048) (iadd (-4332580911/5000000000) (-4243742687/5000000000) (imul_py (-8576954683/10000000000) (-8575692513/10000000000) pt162.2 hd13.1 (by norm_num)) (imul_nx (-88207139/10000000000) (88207139/10000000000) pt162.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5288723549/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496840251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4332580911/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4243742687/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-511329951/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-115959153/1250000000) := imul_px (-511329951/5000000000) (-115959153/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1675548637/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-788357697/5000000000) := imul_px (-1675548637/10000000000) (-788357697/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-959574161/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (232653747/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (975998221/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2134622983/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp125 rp126 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (468465664223161979/12800000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2717195/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5325/1024) (9205/524288) (by norm_num) hx14
  have hc14r : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4841985461/10000000000) := cos_encl2 _ (5325/1024) (isub (2265538203/5000000000) (4841985461/10000000000) (imul_nn (937233949/2000000000) (2343446061/5000000000) pt165.1 hd14.1 (by norm_num)) (imul_nx (-155093339/10000000000) (155093339/10000000000) pt165.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749981377/10000000000) := sin_encl2 _ (5325/1024) (iadd (-8915919759/10000000000) (-8749981377/10000000000) (imul_py (-4416815659/5000000000) (-4416134909/5000000000) pt165.2 hd14.1 (by norm_num)) (imul_px (-82288441/10000000000) (82288441/10000000000) pt165.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2265538203/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4841985461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8915919759/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749981377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (801778731/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (178572907/2000000000) := imul_nn (801778731/10000000000) (178572907/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-411025013/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-774159199/5000000000) := imul_px (-411025013/2500000000) (-774159199/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-15779543/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (562759141/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-668101831/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (117260917/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp127 rp128 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6475665/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12611/2048) (18833/1048576) (by norm_num) hx15
  have hc15r : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1242983141/1250000000) := cos_encl2 _ (12611/2048) (isub (1979462539/2000000000) (1242983141/1250000000) (imul_nn (9919788797/10000000000) (4960694513/5000000000) pt168.1 hd15.1 (by norm_num)) (imul_nx (-11238051/5000000000) (11238051/5000000000) pt168.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268254923/2500000000) := sin_encl2 _ (12611/2048) (iadd (-1429608711/10000000000) (-268254923/2500000000) (imul_py (-1251415123/10000000000) (-7820083/62500000) pt168.2 hd15.1 (by norm_num)) (imul_px (-44548397/2500000000) (44548397/2500000000) pt168.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1979462539/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1242983141/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429608711/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-268254923/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1673813601/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (350874813/2000000000) := imul_nn (1673813601/10000000000) (350874813/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-126111347/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-18146693/1000000000) := imul_px (-126111347/5000000000) (-18146693/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1516018171/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2879892347/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-36812981/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (80967531/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp214 rp215 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (19686766222256897621/512000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (197027/262144) (206685/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1577/2048) (4829/262144) (by norm_num) hx16
  have hc16r : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (913401199/1250000000) := cos_encl2 _ (1577/2048) (isub (3524756907/5000000000) (913401199/1250000000) (imul_nn (287110107/400000000) (7178970731/10000000000) pt213.1 hd16.1 (by norm_num)) (imul_px (-128238861/10000000000) (128238861/10000000000) pt213.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1418747533/2000000000) := sin_encl2 _ (1577/2048) (iadd (3414033191/5000000000) (1418747533/2000000000) (imul_nn (1392062289/2000000000) (3480746301/5000000000) pt213.2 hd16.1 (by norm_num)) (imul_px (-132245063/10000000000) (132245063/10000000000) pt213.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3524756907/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (913401199/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3414033191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1418747533/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (285689981/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (123697963/1000000000) := imul_nn (285689981/2500000000) (123697963/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (221372447/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (600421329/5000000000) := imul_nn (221372447/2000000000) (600421329/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (531755619/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4116871977/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18653771/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1605680313/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (10058615674732243619/256000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1669295/1048576) (1708881/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3299/2048) (19793/1048576) (by norm_num) hx17
  have hc17r : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-211647401/10000000000) := cos_encl2 _ (3299/2048) (isub (-147234401/2500000000) (-211647401/10000000000) (imul_py (-400328163/10000000000) (-200128421/5000000000) pt216.1 hd17.1 (by norm_num)) (imul_px (-188609441/10000000000) (188609441/10000000000) pt216.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999540281/10000000000) := sin_encl2 _ (3299/2048) (iadd (4991323463/5000000000) (9999540281/10000000000) (imul_nn (9990203551/10000000000) (1248997957/1250000000) pt216.2 hd17.1 (by norm_num)) (imul_nx (-60453/80000000) (60453/80000000) pt216.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-147234401/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-211647401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4991323463/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9999540281/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-95898849/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2060679/625000000) := imul_px (-95898849/10000000000) (-2060679/625000000) hp17 hc17 (by norm_num)
  have hi17 : (777558571/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1628261453/10000000000) := imul_nn (777558571/5000000000) (1628261453/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1281439623/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4083901113/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (435413713/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1616970883/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1467651963/10000000000) (-44049487/500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (24153555227/10000000000) (22445734977/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1630280433/10000000000) (-35031543/625000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (21055622831/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (21724987763/5000000000) := iadd (21055622831/10000000000) (21724987763/5000000000) (iadd (708934477/312500000) (22005240107/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7108485971/2000000000) (7086256393/1250000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1162197823/10000000000) (-119738771/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (13218495707/5000000000) (27680444701/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (8460679009/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (31415257553/10000000000) := isub (8460679009/10000000000) (31415257553/10000000000) (isub (3614112371/1000000000) (57852248967/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5666867/5000000000) (34463649/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (21566619661/10000000000) (4520492661/2000000000) hT hi17 (by norm_num)
  have hY := iadd (4315590679/2000000000) (11318463477/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1331205263/10000000000) (-457245351/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-29257823/500000000) (-534571517/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-398316873/5000000000) (127911109/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-77171061039/400000000) (-1925461893081/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1560168457/400000000) (21689605713/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (6348414221/10000000000) (740061593/400000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6065611779/10000000000) (7063269783/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (6207013/5000000) (3195601201/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-83200329/2000000000) (-25720051/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-314136659943/10000000000) (-299431879619/10000000000) hw hi17 (by norm_num)
  have hZI := isub (149507938987/5000000000) (39251007461/1250000000) g3 g4 (by norm_num)
  have hPR2 : (4899006211/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (8196579131/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9862487561/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (33352829621/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4899006211/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9862487561/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (41/64) (21/32) (28429/2048) (2731895/16777216) (4899006211/5000000000) (9862487561/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c93
end EM

#print axioms EM.RB2_H_c93.tile0
#print axioms EM.RB2_H_c93.tile1
#print axioms EM.RB2_H_c93.tile2
#print axioms EM.RB2_H_c93.tile3
#print axioms EM.RB2_H_c93.tile4
#print axioms EM.RB2_H_c93.tile5
#print axioms EM.RB2_H_c93.tile6
#print axioms EM.RB2_H_c93.tile7
#print axioms EM.RB2_H_c93.tile8
#print axioms EM.RB2_H_c93.tile9
