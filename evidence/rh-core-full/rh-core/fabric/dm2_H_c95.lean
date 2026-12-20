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
namespace RB2_H_c95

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

theorem pt0 : ((-2474802373/2500000000) ≤ Real.cos (6725/2048) ∧ Real.cos (6725/2048) ≤ (-9899209491/10000000000)) ∧ ((-1416210243/10000000000) ≤ Real.sin (6725/2048) ∧ Real.sin (6725/2048) ≤ (-708105121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 46 64 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2576311/4194304) :=
  rpow_hi 2 (by norm_num) (45/64) 45 64 (2576311/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 46 64 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (7748973/16777216) :=
  rpow_hi 3 (by norm_num) (45/64) 45 64 (7748973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9598919667/10000000000) ≤ Real.cos (291/1024) ∧ Real.cos (291/1024) ≤ (2399729917/2500000000)) ∧ ((2803701343/10000000000) ≤ Real.sin (291/1024) ∧ Real.sin (291/1024) ≤ (87615667/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 46 64 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (6329897/16777216) :=
  rpow_hi 4 (by norm_num) (45/64) 45 64 (6329897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-390124947/400000000) ≤ Real.cos (3445/1024) ∧ Real.cos (3445/1024) ≤ (-4876561837/5000000000)) ∧ ((-552074417/2500000000) ≤ Real.sin (3445/1024) ∧ Real.sin (3445/1024) ≤ (-2208297667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 46 64 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2705371/8388608) :=
  rpow_hi 5 (by norm_num) (45/64) 45 64 (2705371/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9201527427/10000000000) ≤ Real.cos (3011/512) ∧ Real.cos (3011/512) ≤ (2300381857/2500000000)) ∧ ((-31324769/80000000) ≤ Real.sin (3011/512) ∧ Real.sin (3011/512) ≤ (-978899031/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 46 64 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1189933/4194304) :=
  rpow_hi 6 (by norm_num) (45/64) 45 64 (1189933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-192112209/1250000000) ≤ Real.cos (3533/2048) ∧ Real.cos (3533/2048) ≤ (-1536897671/10000000000)) ∧ ((617574469/625000000) ≤ Real.sin (3533/2048) ∧ Real.sin (3533/2048) ≤ (1976238301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 46 64 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (4270813/16777216) :=
  rpow_hi 7 (by norm_num) (45/64) 45 64 (4270813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2275772139/2500000000) ≤ Real.cos (1827/512) ∧ Real.cos (1827/512) ≤ (-1820617711/2000000000)) ∧ ((-4139296891/10000000000) ≤ Real.sin (1827/512) ∧ Real.sin (1827/512) ≤ (-413929689/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 46 64 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (3888079/16777216) :=
  rpow_hi 8 (by norm_num) (45/64) 45 64 (3888079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2315362609/5000000000) ≤ Real.cos (10637/2048) ∧ Real.cos (10637/2048) ≤ (4630725219/10000000000)) ∧ ((-8863203933/10000000000) ≤ Real.sin (10637/2048) ∧ Real.sin (10637/2048) ≤ (-2215800983/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 46 64 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (223691/1048576) :=
  rpow_hi 9 (by norm_num) (45/64) 45 64 (223691/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9342143627/10000000000) ≤ Real.cos (747/2048) ∧ Real.cos (747/2048) ≤ (2335535907/2500000000)) ∧ ((3567121031/10000000000) ≤ Real.sin (747/2048) ∧ Real.sin (747/2048) ≤ (445890129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 46 64 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (415437/2097152) :=
  rpow_hi 10 (by norm_num) (45/64) 45 64 (415437/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-8528241/78125000) ≤ Real.cos (3441/2048) ∧ Real.cos (3441/2048) ≤ (-1091614847/10000000000)) ∧ ((994024029/1000000000) ≤ Real.sin (3441/2048) ∧ Real.sin (3441/2048) ≤ (9940240291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 46 64 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (388509/2097152) :=
  rpow_hi 11 (by norm_num) (45/64) 45 64 (388509/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4935614839/5000000000) ≤ Real.cos (6763/2048) ∧ Real.cos (6763/2048) ≤ (-9871229677/10000000000)) ∧ ((-799816333/5000000000) ≤ Real.sin (6763/2048) ∧ Real.sin (6763/2048) ≤ (-319926533/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (45/64) 45 64 (10305239/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 44 64 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-8699891109/10000000000) ≤ Real.cos (2689/1024) ∧ Real.cos (2689/1024) ≤ (-2174972777/2500000000)) ∧ ((4930709351/10000000000) ≤ Real.sin (2689/1024) ∧ Real.sin (2689/1024) ≤ (616338669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (45/64) 45 64 (968621/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 44 64 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((9489832147/10000000000) ≤ Real.cos (657/2048) ∧ Real.cos (657/2048) ≤ (2372458037/2500000000)) ∧ ((394158237/1250000000) ≤ Real.sin (657/2048) ∧ Real.sin (657/2048) ≤ (3153265897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (45/64) 45 64 (1582473/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 44 64 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-1930108699/2000000000) ≤ Real.cos (6977/2048) ∧ Real.cos (6977/2048) ≤ (-4825271747/5000000000)) ∧ ((-163781131/625000000) ≤ Real.sin (6977/2048) ∧ Real.sin (6977/2048) ≤ (-524099619/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (45/64) 45 64 (5410737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 44 64 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((9376594703/10000000000) ≤ Real.cos (12141/2048) ∧ Real.cos (12141/2048) ≤ (586037169/625000000)) ∧ ((-434444181/1250000000) ≤ Real.sin (12141/2048) ∧ Real.sin (12141/2048) ≤ (-3475553447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (45/64) 45 64 (4759727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 44 64 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-1020630171/5000000000) ≤ Real.cos (1819/1024) ∧ Real.cos (1819/1024) ≤ (-2041260341/10000000000)) ∧ ((1957889233/2000000000) ≤ Real.sin (1819/1024) ∧ Real.sin (1819/1024) ≤ (4894723083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (45/64) 45 64 (533851/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 44 64 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-110790307/125000000) ≤ Real.cos (1855/512) ∧ Real.cos (1855/512) ≤ (-8863224559/10000000000)) ∧ ((-4630685739/10000000000) ≤ Real.sin (1855/512) ∧ Real.sin (1855/512) ≤ (-2315342869/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (45/64) 45 64 (1944037/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 44 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((2568810529/5000000000) ≤ Real.cos (2689/512) ∧ Real.cos (2689/512) ≤ (5137621059/10000000000)) ∧ ((-8579326889/10000000000) ≤ Real.sin (2689/512) ∧ Real.sin (2689/512) ≤ (-1072415861/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (45/64) 45 64 (3579051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 44 64 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9107163293/10000000000) ≤ Real.cos (109/256) ∧ Real.cos (109/256) ≤ (4553581647/5000000000)) ∧ ((258145253/625000000) ≤ Real.sin (109/256) ∧ Real.sin (109/256) ≤ (4130324049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (45/64) 45 64 (3323491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 44 64 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1719965021/10000000000) ≤ Real.cos (3571/2048) ∧ Real.cos (3571/2048) ≤ (-85998251/500000000)) ∧ ((4925487801/5000000000) ≤ Real.sin (3571/2048) ∧ Real.sin (3571/2048) ≤ (9850975603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (45/64) 45 64 (3108067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 44 64 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2452708599/2500000000) ≤ Real.cos (6035/2048) ∧ Real.cos (6035/2048) ≤ (-1962166879/2000000000)) ∧ ((967926709/5000000000) ≤ Real.sin (6035/2048) ∧ Real.sin (6035/2048) ≤ (1935853419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (45/64) 45 64 (2923615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 44 64 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 24 32 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 23 32 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 24 32 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 23 32 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 12 (by norm_num) (3/4) 24 32 (2602157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2812281/16777216) :=
  rpow_hi 12 (by norm_num) (23/32) 23 32 (2812281/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 13 (by norm_num) (3/4) 24 32 (2450541/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((13:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2655055/16777216) :=
  rpow_hi 13 (by norm_num) (23/32) 23 32 (2655055/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-123009009/125000000) ≤ Real.cos (425/128) ∧ Real.cos (425/128) ≤ (-9840720719/10000000000)) ∧ ((-1777699561/10000000000) ≤ Real.sin (425/128) ∧ Real.sin (425/128) ≤ (-44442489/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-8838308341/10000000000) ≤ Real.cos (5437/2048) ∧ Real.cos (5437/2048) ≤ (-441915417/500000000)) ∧ ((2339033223/5000000000) ≤ Real.sin (5437/2048) ∧ Real.sin (5437/2048) ≤ (4678066447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((9368019193/10000000000) ≤ Real.cos (183/512) ∧ Real.cos (183/512) ≤ (4684009597/5000000000)) ∧ ((1749301031/5000000000) ≤ Real.sin (183/512) ∧ Real.sin (183/512) ≤ (3498602063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-74457427/78125000) ≤ Real.cos (883/256) ∧ Real.cos (883/256) ≤ (-1906110131/2000000000)) ∧ ((-302797031/1000000000) ≤ Real.sin (883/256) ∧ Real.sin (883/256) ≤ (-3027970309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((9529152067/10000000000) ≤ Real.cos (12237/2048) ∧ Real.cos (12237/2048) ≤ (2382288017/2500000000)) ∧ ((-379046107/1250000000) ≤ Real.sin (12237/2048) ∧ Real.sin (12237/2048) ≤ (-606473771/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-8596859723/10000000000) ≤ Real.cos (1883/512) ∧ Real.cos (1883/512) ≤ (-4298429861/5000000000)) ∧ ((-5108228941/10000000000) ≤ Real.sin (1883/512) ∧ Real.sin (1883/512) ≤ (-255411447/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((351446179/625000000) ≤ Real.cos (5437/1024) ∧ Real.cos (5437/1024) ≤ (1124627773/2000000000)) ∧ ((-8269238739/10000000000) ≤ Real.sin (5437/1024) ∧ Real.sin (5437/1024) ≤ (-4134619369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((442027493/500000000) ≤ Real.cos (249/512) ∧ Real.cos (249/512) ≤ (8840549861/10000000000)) ∧ ((1168457267/2500000000) ≤ Real.sin (249/512) ∧ Real.sin (249/512) ≤ (4673829069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-1168319973/5000000000) ≤ Real.cos (925/512) ∧ Real.cos (925/512) ≤ (-467327989/2000000000)) ∧ ((4861587029/5000000000) ≤ Real.sin (925/512) ∧ Real.sin (925/512) ≤ (9723174059/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-9916413509/10000000000) ≤ Real.cos (6169/2048) ∧ Real.cos (6169/2048) ≤ (-2479103377/2500000000)) ∧ ((1290249247/10000000000) ≤ Real.sin (6169/2048) ∧ Real.sin (6169/2048) ≤ (40320289/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-2785156843/5000000000) ≤ Real.cos (8441/2048) ∧ Real.cos (8441/2048) ≤ (-1114062737/2000000000)) ∧ ((-1038114317/1250000000) ≤ Real.sin (8441/2048) ∧ Real.sin (8441/2048) ≤ (-1660982907/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (45/64) 45 64 (1381809/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 44 64 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((843836797/2000000000) ≤ Real.cos (10543/2048) ∧ Real.cos (10543/2048) ≤ (2109591993/5000000000)) ∧ ((-4533169049/5000000000) ≤ Real.sin (10543/2048) ∧ Real.sin (10543/2048) ≤ (-9066338097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (45/64) 45 64 (2623301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (683435/4194304) :=
  rpow_hi 14 (by norm_num) (11/16) 44 64 (683435/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 46 64 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((12:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (730905/4194304) :=
  rpow_hi 12 (by norm_num) (45/64) 45 64 (730905/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-9806044037/10000000000) ≤ Real.cos (3419/1024) ∧ Real.cos (3419/1024) ≤ (-2451511009/2500000000)) ∧ ((-1959974581/10000000000) ≤ Real.sin (3419/1024) ∧ Real.sin (3419/1024) ≤ (-97998729/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-1794309749/2000000000) ≤ Real.cos (5497/2048) ∧ Real.cos (5497/2048) ≤ (-1121443593/1250000000)) ∧ ((2208580603/5000000000) ≤ Real.sin (5497/2048) ∧ Real.sin (5497/2048) ≤ (4417161207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((184672883/200000000) ≤ Real.cos (807/2048) ∧ Real.cos (807/2048) ≤ (9233644151/10000000000)) ∧ ((3839246761/10000000000) ≤ Real.sin (807/2048) ∧ Real.sin (807/2048) ≤ (1919623381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-4696680833/5000000000) ≤ Real.cos (7151/2048) ∧ Real.cos (7151/2048) ≤ (-1878672333/2000000000)) ∧ ((-34299791/100000000) ≤ Real.sin (7151/2048) ∧ Real.sin (7151/2048) ≤ (-3429979099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((1207754379/1250000000) ≤ Real.cos (6167/1024) ∧ Real.cos (6167/1024) ≤ (9662035033/10000000000)) ∧ ((-64445127/250000000) ≤ Real.sin (6167/1024) ∧ Real.sin (6167/1024) ≤ (-2577805079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-3032581091/10000000000) ≤ Real.cos (481/256) ∧ Real.cos (481/256) ≤ (-303258109/1000000000)) ∧ ((9529084527/10000000000) ≤ Real.sin (481/256) ∧ Real.sin (481/256) ≤ (595567783/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-8302069511/10000000000) ≤ Real.cos (7645/2048) ∧ Real.cos (7645/2048) ≤ (-830206951/1000000000)) ∧ ((-5574553063/10000000000) ≤ Real.sin (7645/2048) ∧ Real.sin (7645/2048) ≤ (-2787276531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((6093866651/10000000000) ≤ Real.cos (10993/2048) ∧ Real.cos (10993/2048) ≤ (1523466663/2500000000)) ∧ ((-7928731881/10000000000) ≤ Real.sin (10993/2048) ∧ Real.sin (10993/2048) ≤ (-198218297/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((4270768771/5000000000) ≤ Real.cos (35/64) ∧ Real.cos (35/64) ≤ (8541537543/10000000000)) ∧ ((5200205419/10000000000) ≤ Real.sin (35/64) ∧ Real.sin (35/64) ≤ (260010271/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-2948713321/10000000000) ≤ Real.cos (1915/1024) ∧ Real.cos (1915/1024) ≤ (-73717833/250000000)) ∧ ((9555369681/10000000000) ≤ Real.sin (1915/1024) ∧ Real.sin (1915/1024) ≤ (4777684841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-1995973209/2000000000) ≤ Real.cos (197/64) ∧ Real.cos (197/64) ≤ (-2494966511/2500000000)) ∧ ((634250527/10000000000) ≤ Real.sin (197/64) ∧ Real.sin (197/64) ≤ (19820329/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-2499243753/5000000000) ≤ Real.cos (8579/2048) ∧ Real.cos (8579/2048) ≤ (-999697501/2000000000)) ∧ ((-8661127101/10000000000) ≤ Real.sin (8579/2048) ∧ Real.sin (8579/2048) ≤ (-86611271/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((1210359679/2500000000) ≤ Real.cos (5343/1024) ∧ Real.cos (5343/1024) ≤ (4841438717/10000000000)) ∧ ((-4374942033/5000000000) ≤ Real.sin (5343/1024) ∧ Real.sin (5343/1024) ≤ (-1749976813/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((1988370531/2000000000) ≤ Real.cos (12647/2048) ∧ Real.cos (12647/2048) ≤ (621365791/625000000)) ∧ ((-215366271/2000000000) ≤ Real.sin (12647/2048) ∧ Real.sin (12647/2048) ≤ (-538415677/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (45/64) 45 64 (2499081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((15:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2607099/16777216) :=
  rpow_hi 15 (by norm_num) (11/16) 44 64 (2607099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((352601843/500000000) ≤ Real.cos (807/1024) ∧ Real.cos (807/1024) ≤ (7052036861/10000000000)) ∧ ((22156399/31250000) ≤ Real.sin (807/1024) ∧ Real.sin (807/1024) ≤ (7090047681/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (45/64) 45 64 (1194105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((16:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2493951/16777216) :=
  rpow_hi 16 (by norm_num) (11/16) 44 64 (2493951/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-73815139/1250000000) ≤ Real.cos (1669/1024) ∧ Real.cos (1669/1024) ≤ (-590521111/10000000000)) ∧ ((4991274507/5000000000) ≤ Real.sin (1669/1024) ∧ Real.sin (1669/1024) ≤ (1996509803/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (45/64) 45 64 (572137/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((17:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2392141/16777216) :=
  rpow_hi 17 (by norm_num) (11/16) 44 64 (2392141/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (549599/4194304) ≤ (((18:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (45/64) 45 64 (549599/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((18:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2299961/16777216) :=
  rpow_hi 18 (by norm_num) (11/16) 44 64 (2299961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-4997402411/5000000000) ≤ Real.cos (1625/512) ∧ Real.cos (1625/512) ≤ (-9994804821/10000000000)) ∧ ((-32229889/1000000000) ≤ Real.sin (1625/512) ∧ Real.sin (1625/512) ≤ (-322298889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1058195/8388608) ≤ (((19:ℕ)):ℝ)^(-((45/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (45/64) 45 64 (1058195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((19:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1108019/8388608) :=
  rpow_hi 19 (by norm_num) (11/16) 44 64 (1108019/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 46 64 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((13:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (2763623/16777216) :=
  rpow_hi 13 (by norm_num) (45/64) 45 64 (2763623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (23/32) 46 64 (2517329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((14:ℕ)):ℝ)^(-((45/64):ℝ)) ≤ (1311653/8388608) :=
  rpow_hi 14 (by norm_num) (45/64) 45 64 (1311653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 14 (by norm_num) (3/4) 24 32 (2318053/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((14:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1258667/8388608) :=
  rpow_hi 14 (by norm_num) (23/32) 23 32 (1258667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((1967979833/2000000000) ≤ Real.cos (12501/2048) ∧ Real.cos (12501/2048) ≤ (4919949583/5000000000)) ∧ ((-8911207/50000000) ≤ Real.sin (12501/2048) ∧ Real.sin (12501/2048) ≤ (-1782241399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 15 (by norm_num) (3/4) 24 32 (2201157/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((15:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2395547/16777216) :=
  rpow_hi 15 (by norm_num) (23/32) 23 32 (2395547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((3775978361/5000000000) ≤ Real.cos (183/256) ∧ Real.cos (183/256) ≤ (7551956723/10000000000)) ∧ ((6554994253/10000000000) ≤ Real.sin (183/256) ∧ Real.sin (183/256) ≤ (3277497127/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (1048575/8388608) ≤ (((16:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 16 (by norm_num) (3/4) 24 32 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((16:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2286963/16777216) :=
  rpow_hi 16 (by norm_num) (23/32) 23 32 (2286963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((156199103/10000000000) ≤ Real.cos (3185/2048) ∧ Real.cos (3185/2048) ≤ (2440611/156250000)) ∧ ((9998780017/10000000000) ≤ Real.sin (3185/2048) ∧ Real.sin (3185/2048) ≤ (4999390009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2003931/16777216) ≤ (((17:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 17 (by norm_num) (3/4) 24 32 (2003931/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((17:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2189451/16777216) :=
  rpow_hi 17 (by norm_num) (23/32) 23 32 (2189451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (122340477368665971/12800000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433499/1048576) (3452901/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6725/2048) (9701/1048576) (by norm_num) hx2
  have hc2r : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885683641/10000000000) := cos_encl2 _ (6725/2048) (isub (-1982462339/2000000000) (-9885683641/10000000000) (imul_py (-2474802373/2500000000) (-2474696461/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-13102203/10000000000) (13102203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16557077/125000000) := sin_encl2 _ (6725/2048) (iadd (-376948429/2500000000) (-16557077/125000000) (imul_py (-1416210243/10000000000) (-1416149633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-91583473/10000000000) (91583473/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885683641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-16557077/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-304427119/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3003386933/5000000000) := imul_px (-304427119/500000000) (-3003386933/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-231536957/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-804837549/10000000000) := imul_px (-231536957/2500000000) (-804837549/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (195572881/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1996613067/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-231536957/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-804837549/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (193905068949756917/12800000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2738749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5319/2048) (15421/1048576) (by norm_num) hx3
  have hc3r : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8477159583/10000000000) := cos_encl2 _ (5319/2048) (isub (-4315211701/5000000000) (-8477159583/10000000000) (imul_py (-8554254031/10000000000) (-4276664477/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-76169371/10000000000) (76169371/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5305064463/10000000000) := sin_encl2 _ (5319/2048) (iadd (5052896181/10000000000) (5305064463/10000000000) (imul_nn (5178700273/10000000000) (5179260371/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-31451023/2500000000) (31451023/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8477159583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5305064463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3986174937/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-481093329/1250000000) := imul_px (-3986174937/10000000000) (-481093329/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2294084117/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1225137749/5000000000) := imul_nn (2294084117/10000000000) (1225137749/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-74717317/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (72239751/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1367936289/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1645437949/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (244680954737496087/12800000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278563/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (291/1024) (19421/1048576) (by norm_num) hx4
  have hc4r : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9650847887/10000000000) := cos_encl2 _ (291/1024) (isub (4772672523/5000000000) (9650847887/10000000000) (imul_nn (1919454653/2000000000) (2399729917/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-51928219/10000000000) (51928219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981485901/10000000000) := sin_encl2 _ (291/1024) (iadd (328179487/1250000000) (2981485901/10000000000) (imul_nn (2803220453/10000000000) (87615667/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-177784557/10000000000) (177784557/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9650847887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981485901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (440525273/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3641180581/10000000000) := imul_nn (440525273/1250000000) (3641180581/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (484663827/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1124888579/10000000000) := imul_nn (484663827/5000000000) (1124888579/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3449484867/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3785660083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2337263943/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2705397/9765625) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (568131583088907951/25600000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (876345/262144) (887495/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3445/1024) (5575/262144) (by norm_num) hx5
  have hc5r : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703954361/10000000000) := cos_encl2 _ (3445/1024) (isub (-9800087403/10000000000) (-9703954361/10000000000) (imul_py (-390124947/400000000) (-9750918089/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2935233/625000000) (2935233/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2000379209/10000000000) := sin_encl2 _ (3445/1024) (iadd (-1207858369/5000000000) (-2000379209/10000000000) (imul_py (-552074417/2500000000) (-2207798279/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-20741907/1000000000) (20741907/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703954361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2000379209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1580290333/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3051854643/10000000000) := imul_px (-1580290333/5000000000) (-3051854643/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-48692599/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-629111221/10000000000) := imul_px (-48692599/625000000) (-629111221/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (288904201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1146571/15625000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1558182359/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2141215307/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (632491092637173713/25600000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6191415/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3011/512) (24887/1048576) (by norm_num) hx6
  have hc6r : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (185889211/200000000) := cos_encl2 _ (3011/512) (isub (9106002661/10000000000) (185889211/200000000) (imul_nn (9198935783/10000000000) (2300381857/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-46466561/5000000000) (46466561/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-231006461/625000000) := sin_encl2 _ (3011/512) (iadd (-4133986031/10000000000) (-231006461/625000000) (imul_py (-31324769/80000000) (-1957246641/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-109194953/5000000000) (109194953/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (185889211/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-231006461/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (502413551/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2636858303/10000000000) := imul_nn (502413551/2000000000) (2636858303/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-146602583/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-127455241/1250000000) := imul_px (-146602583/1250000000) (-127455241/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (700242989/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3370663743/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (77072339/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1121573379/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (686906282616195787/25600000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1781893/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3533/2048) (27003/1048576) (by norm_num) hx7
  have hc7r : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1281926947/10000000000) := cos_encl2 _ (3533/2048) (isub (-27989981/156250000) (-1281926947/10000000000) (imul_py (-192112209/1250000000) (-1536388059/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31807639/1250000000) (31807639/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960384899/5000000000) := sin_encl2 _ (3533/2048) (iadd (9838336761/10000000000) (4960384899/5000000000) (imul_nn (4938957527/5000000000) (1976238301/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-39578293/10000000000) (39578293/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1281926947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4960384899/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-91201763/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-158277353/5000000000) := imul_px (-91201763/2000000000) (-158277353/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2429445619/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (505086811/2000000000) := imul_nn (2429445619/10000000000) (505086811/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2344963141/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3054109037/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1407403657/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1823503717/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (734042864212652053/25600000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3770589/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/512) (28893/1048576) (by norm_num) hx8
  have hc8r : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8985576483/10000000000) := cos_encl2 _ (1827/512) (isub (-4608572431/5000000000) (-8985576483/10000000000) (imul_py (-2275772139/2500000000) (-9099632789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-57028153/5000000000) (57028153/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886894343/10000000000) := sin_encl2 _ (1827/512) (iadd (-878025611/2000000000) (-3886894343/10000000000) (imul_py (-4139296891/10000000000) (-4137725507/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-62707791/2500000000) (62707791/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8985576483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886894343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2136050903/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2015810497/10000000000) := imul_px (-2136050903/10000000000) (-2015810497/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1017401499/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-871979937/10000000000) := imul_px (-1017401499/10000000000) (-871979937/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (104456119/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (51914927/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (359481163/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2775027497/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (193905068949838813/6400000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1353929/262144) (1369143/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10637/2048) (7607/262144) (by norm_num) hx9
  have hc9r : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (977584247/2000000000) := cos_encl2 _ (10637/2048) (isub (437157951/1000000000) (977584247/2000000000) (imul_nn (2314387763/5000000000) (4630725219/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-16074751/625000000) (16074751/625000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090636997/1250000000) := sin_encl2 _ (10637/2048) (iadd (-449879009/500000000) (-1090636997/1250000000) (imul_py (-8863203933/10000000000) (-8859472223/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-134376247/10000000000) (134376247/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (977584247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1090636997/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (90110677/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1042732229/10000000000) := imul_nn (90110677/1000000000) (1042732229/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-959719519/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-899245117/5000000000) := imul_px (-959719519/5000000000) (-899245117/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (17344047/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2081030769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-122033223/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (976537263/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (81281253782656783/2560000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (87611/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (747/2048) (8005/262144) (by norm_num) hx10
  have hc10r : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9451071561/10000000000) := cos_encl2 _ (747/2048) (isub (9228859979/10000000000) (9451071561/10000000000) (imul_nn (1167223489/1250000000) (2335535907/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-108927933/10000000000) (108927933/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926199409/5000000000) := sin_encl2 _ (747/2048) (iadd (3280180097/10000000000) (1926199409/5000000000) (imul_nn (3565457883/10000000000) (445890129/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-142638893/5000000000) (142638893/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9451071561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1926199409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1763590597/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (58506799/312500000) := imul_nn (1763590597/10000000000) (58506799/312500000) hp10 hc10 (by norm_num)
  have hi10 : (78353323/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (38157201/500000000) := imul_nn (78353323/1250000000) (38157201/500000000) hp10 hs10 (by norm_num)
  have hS10 : (574721921/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3953248337/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (504793361/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1739681283/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (423228515648747101/12800000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (864193/524288) (897599/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3441/2048) (16703/524288) (by norm_num) hx11
  have hc11r : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774380283/10000000000) := cos_encl2 _ (3441/2048) (isub (-1408295439/10000000000) (-774380283/10000000000) (imul_py (-8528241/78125000) (-545530437/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-316680591/10000000000) (316680591/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987508721/5000000000) := sin_encl2 _ (3441/2048) (iadd (9900418663/10000000000) (4987508721/5000000000) (imul_nn (4967597907/5000000000) (9940240291/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-34777151/10000000000) (34777151/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-774380283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4987508721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-52178903/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-5527299/400000000) := imul_px (-52178903/2000000000) (-5527299/400000000) hp11 hc11 (by norm_num)
  have hi11 : (1766657011/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1847927119/10000000000) := imul_nn (1766657011/10000000000) (1847927119/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (261271509/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1907532931/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (567862593/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1793804201/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-566298839/5000000000) (-734826119/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (6264234229/2000000000) (396514813/80000000) hT hI11 (by norm_num)
  have e3 := icmul (-573967933/2000000000) (-60800289/400000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (13659366901/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (47309518281/10000000000) := iadd (13659366901/5000000000) (47309518281/10000000000) (iadd (30188573467/10000000000) (24414762753/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3602689167/1000000000) (5270677417/1000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-213014249/2000000000) (-638845417/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (19433227121/10000000000) (20327198309/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8169269389/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (17169309147/5000000000) := isub (8169269389/5000000000) (17169309147/5000000000) (isub (36665737087/10000000000) (10754369083/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (38863821/10000000000) (3872653/500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (1218027197/500000000) (25529907181/10000000000) hT hi11 (by norm_num)
  have hY := iadd (24399407761/10000000000) (25607360241/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-901092457/2500000000) (-29771981/156250000) hT hr11 (by norm_num)
  have v2 := imul_py (-137150841/2500000000) (-124218071/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-388437193/1250000000) (-67840171/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955397381783/5000000000) (-1903359985351/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (28009033203/5000000000) (60442504883/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (26301099359/10000000000) (49851587311/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (395858839/400000000) (1396166799/1250000000) hwi hi11 (by norm_num)
  have hZ := iadd (18098785167/5000000000) (61020921703/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7884559/50000000) (-387035753/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-88275236561/2500000000) (-336258426257/10000000000) hw hi11 (by norm_num)
  have hZI := isub (334681514457/10000000000) (176163437369/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7394638849/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (35572094111/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9776203253/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (38561510057/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7394638849/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9776203253/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (45/64) (23/32) (14147/1024) (388509/2097152) (7394638849/5000000000) (9776203253/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (4902976581684185529/512000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452897/1048576) (3472415/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6763/2048) (9759/1048576) (by norm_num) hx2
  have hc2r : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9855914527/10000000000) := cos_encl2 _ (6763/2048) (isub (-154470583/156250000) (-9855914527/10000000000) (imul_py (-4935614839/5000000000) (-9870802161/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-7443817/5000000000) (7443817/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753846381/5000000000) := sin_encl2 _ (6763/2048) (iadd (-169150329/1000000000) (-753846381/5000000000) (imul_py (-799816333/5000000000) (-799781693/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-2870957/312500000) (2870957/312500000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9855914527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-753846381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6138577553/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3026949011/5000000000) := imul_px (-6138577553/10000000000) (-3026949011/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-16410993/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-926085367/10000000000) := imul_px (-16410993/156250000) (-926085367/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3861422447/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1973050989/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-16410993/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-926085367/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (7771034023887283583/512000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2738281/1048576) (2768791/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2689/1024) (15255/1048576) (by norm_num) hx3
  have hc3r : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431361849/500000000) := cos_encl2 _ (2689/1024) (isub (-8771624557/10000000000) (-431361849/500000000) (imul_py (-8699891109/10000000000) (-2174742607/2500000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-8966681/1250000000) (8966681/1250000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5057277993/10000000000) := sin_encl2 _ (2689/1024) (iadd (480361891/1000000000) (5057277993/10000000000) (imul_nn (4930187551/10000000000) (616338669/1250000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-126568641/10000000000) (126568641/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-431361849/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5057277993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4121538141/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3984700637/10000000000) := imul_px (-4121538141/10000000000) (-3984700637/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (221866901/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2376271807/10000000000) := imul_nn (221866901/1000000000) (2376271807/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-130057847/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-38598659/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (584182729/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (36254661/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (9805953163374949413/512000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317035/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (657/2048) (19349/1048576) (by norm_num) hx4
  have hc4r : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9548018243/10000000000) := cos_encl2 _ (657/2048) (isub (9430030407/10000000000) (9548018243/10000000000) (imul_nn (4744108251/5000000000) (2372458037/2500000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-11637219/2000000000) (11637219/2000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (665675679/2000000000) := sin_encl2 _ (657/2048) (iadd (1488808277/5000000000) (665675679/2000000000) (imul_nn (788182263/2500000000) (3153265897/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-87556249/5000000000) (87556249/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9548018243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (665675679/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (222366579/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1840632981/5000000000) := imul_nn (222366579/625000000) (1840632981/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (56171391/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1283265887/10000000000) := imul_nn (56171391/500000000) (1283265887/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (329774957/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3642667303/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1145896639/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2733452327/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (22768718147192013549/1024000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774985/524288) (1797239/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6977/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592755091/10000000000) := cos_encl2 _ (6977/2048) (isub (-1941231701/2000000000) (-9592755091/10000000000) (imul_py (-1930108699/2000000000) (-9648370101/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-5561501/1000000000) (5561501/1000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-241509379/1000000000) := sin_encl2 _ (6977/2048) (iadd (-35316403/125000000) (-241509379/1000000000) (imul_py (-163781131/625000000) (-1309953967/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-3200221/156250000) (3200221/156250000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592755091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241509379/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3210005193/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1546856013/5000000000) := imul_px (-3210005193/10000000000) (-1546856013/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-934382739/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-19471999/250000000) := imul_px (-934382739/10000000000) (-19471999/250000000) hp5 hs5 (by norm_num)
  have hS5 : (87744377/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (548955277/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1357410539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1954572367/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (25348021211156080787/1024000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6191179/1048576) (6241205/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12141/2048) (25013/1048576) (by norm_num) hx6
  have hc6r : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891900289/2000000000) := cos_encl2 _ (12141/2048) (isub (9291020201/10000000000) (1891900289/2000000000) (imul_nn (4686963471/5000000000) (586037169/625000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-82906741/10000000000) (82906741/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3250892919/10000000000) := sin_encl2 _ (12141/2048) (iadd (-231201571/625000000) (-3250892919/10000000000) (imul_py (-434444181/1250000000) (-3474564607/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-27958961/1250000000) (27958961/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891900289/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3250892919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2635879499/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1379937823/5000000000) := imul_nn (2635879499/10000000000) (1379937823/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1079274783/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-922284293/10000000000) := imul_px (-1079274783/10000000000) (-922284293/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (680905969/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3308830923/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (69533939/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (516144037/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835613/1048576) (1889699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1819/1024) (27043/1048576) (by norm_num) hx7
  have hc7r : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894054783/5000000000) := cos_encl2 _ (1819/1024) (isub (-2293732259/10000000000) (-894054783/5000000000) (imul_py (-1020630171/5000000000) (-2040581483/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-252471917/10000000000) (252471917/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842090709/10000000000) := sin_encl2 _ (1819/1024) (iadd (9733545969/10000000000) (9842090709/10000000000) (imul_nn (611636907/625000000) (4894723083/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-52644543/10000000000) (52644543/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-894054783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9842090709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-601919029/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-455181159/10000000000) := imul_px (-601919029/10000000000) (-455181159/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (12388857/50000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (516550409/2000000000) := imul_nn (12388857/50000000) (516550409/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2121704847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (713412441/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (688976789/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3615040119/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770283/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1855/512) (28757/1048576) (by norm_num) hx8
  have hc8r : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746579153/2000000000) := cos_encl2 _ (1855/512) (isub (-1123777531/1250000000) (-1746579153/2000000000) (imul_py (-110790307/125000000) (-8859891453/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-15874461/1250000000) (15874461/1250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87717441/200000000) := sin_encl2 _ (1855/512) (iadd (-487375801/1000000000) (-87717441/200000000) (imul_py (-4630685739/10000000000) (-4628944321/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-243072271/10000000000) (243072271/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1746579153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-87717441/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-538066891/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2023824749/10000000000) := imul_px (-538066891/2500000000) (-2023824749/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-583391229/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-63525867/625000000) := imul_px (-583391229/5000000000) (-63525867/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-30562717/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (165965003/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (794562349/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2598626247/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (7771034023890565687/256000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476563/1048576) (5537581/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2689/512) (30509/1048576) (by norm_num) hx9
  have hc9r : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5387242149/10000000000) := cos_encl2 _ (2689/512) (isub (4885825323/10000000000) (5387242149/10000000000) (imul_nn (5135446413/10000000000) (5137621059/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-24962109/1000000000) (24962109/1000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8426213021/10000000000) := sin_encl2 _ (2689/512) (iadd (-272775291/312500000) (-8426213021/10000000000) (imul_py (-8579326889/10000000000) (-2143923861/2500000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-149482423/10000000000) (149482423/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5387242149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8426213021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (521141827/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (18584253/156250000) := imul_nn (521141827/5000000000) (18584253/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-240892681/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-898773853/5000000000) := imul_px (-240892681/1250000000) (-898773853/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1011720937/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2019217207/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1352067/40000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (801078541/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (3257467131057352717/102400000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (478455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (109/256) (31991/1048576) (by norm_num) hx10
  have hc10r : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (923317533/1000000000) := cos_encl2 _ (109/256) (isub (2244228197/2500000000) (923317533/1000000000) (imul_nn (1137865603/1250000000) (4553581647/5000000000) pt54.1 hd10.1 (by norm_num)) (imul_px (-31503009/2500000000) (31503009/2500000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4408174449/10000000000) := sin_encl2 _ (109/256) (iadd (3850551397/10000000000) (4408174449/10000000000) (imul_nn (4128401797/10000000000) (4130324049/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-347313/12500000) (347313/12500000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (923317533/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4408174449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1778286031/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (29625893/156250000) := imul_nn (1778286031/10000000000) (29625893/156250000) hp10 hc10 (by norm_num)
  have hi10 : (381388453/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (905230367/10000000000) := imul_nn (381388453/5000000000) (905230367/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (348750871/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3915274359/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (106190039/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (426577227/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (16961512212132649399/512000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (930759/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3571/2048) (16583/524288) (by norm_num) hx11
  have hc11r : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70376131/500000000) := cos_encl2 _ (3571/2048) (isub (-2031547069/10000000000) (-70376131/500000000) (imul_py (-1719965021/10000000000) (-429776167/2500000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-9736939/312500000) (9736939/312500000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (154771521/156250000) := sin_encl2 _ (3571/2048) (iadd (9791646259/10000000000) (154771521/156250000) (imul_nn (307689/312500) (9850975603/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-54401741/10000000000) (54401741/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-70376131/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (154771521/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-3907237/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-10430037/400000000) := imul_px (-3907237/100000000) (-10430037/400000000) hp11 hc11 (by norm_num)
  have hi11 : (906976837/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (38101659/200000000) := imul_nn (906976837/5000000000) (38101659/200000000) hp11 hs11 (by norm_num)
  have hS11 : (599820817/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1827261717/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (223871383/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1805695929/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055447/1048576) (3124393/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6035/2048) (34473/1048576) (by norm_num) hx12
  have hc12r : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948377863/2000000000) := cos_encl2 _ (6035/2048) (isub (-4937238771/5000000000) (-1948377863/2000000000) (imul_py (-2452708599/2500000000) (-9805532461/10000000000) pt60.1 hd12.1 (by norm_num)) (imul_px (-31821573/5000000000) (31821573/5000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (451678911/2000000000) := sin_encl2 _ (6035/2048) (iadd (322453223/2000000000) (451678911/2000000000) (imul_nn (1934807251/10000000000) (1935853419/10000000000) pt60.2 hd12.1 (by norm_num)) (imul_nx (-20158821/625000000) (20158821/625000000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1948377863/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (451678911/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1788864207/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-16976317/100000000) := imul_px (-1788864207/10000000000) (-16976317/100000000) hp12 hc12 (by norm_num)
  have hi12 : (280955159/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (10228291/250000000) := imul_nn (280955159/10000000000) (10228291/250000000) hp12 hs12 (by norm_num)
  have hS12 : (610419061/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (978445867/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2519668989/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2010261749/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-611528667/10000000000) (-90609079/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (34810309753/10000000000) (55651269591/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5366592621/2500000000) (-50928951/25000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6366205301/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (35098471033/10000000000) := iadd (6366205301/5000000000) (35098471033/10000000000) (iadd (17099390543/5000000000) (55470051433/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8433201617/10000000000) (27086897889/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-628206797/5000000000) (-748026731/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (842865477/2500000000) (30684873/62500000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1067912167/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (998873983/400000000) := isub (1067912167/2500000000) (998873983/400000000) (isub (2295307087/2500000000) (28343311483/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (50398441/1000000000) (111804013/2000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (970379061/2500000000) (5663117057/10000000000) hT hi12 (by norm_num)
  have hY := iadd (2192750327/5000000000) (3111068561/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24761094991/10000000000) (-11726755693/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-63926819/5000000000) (-41704281/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-24677686429/10000000000) (-5831414437/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918150672913/10000000000) (-1910701990127/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237991333/625000000) (11246459961/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (324366826769/10000000000) (343131108241/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1455568591/10000000000) (460128261/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (2036389971/62500000) (172715874773/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-251479871/250000000) (-8795066769/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-39238806529/5000000000) (-53682158143/10000000000) hw hi12 (by norm_num)
  have hZI := isub (43622963303/10000000000) (69682546289/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2970999391/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (35304552301/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16237414787/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (18897299681/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2970999391/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16237414787/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (11/16) (45/64) (7087/512) (3039367/16777216) (2970999391/2500000000) (16237414787/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (4902976581684185529/512000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452897/1048576) (3472415/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6763/2048) (9759/1048576) (by norm_num) hx2
  have hc2r : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9855914527/10000000000) := cos_encl2 _ (6763/2048) (isub (-154470583/156250000) (-9855914527/10000000000) (imul_py (-4935614839/5000000000) (-9870802161/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-7443817/5000000000) (7443817/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753846381/5000000000) := sin_encl2 _ (6763/2048) (iadd (-169150329/1000000000) (-753846381/5000000000) (imul_py (-799816333/5000000000) (-799781693/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-2870957/312500000) (2870957/312500000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9855914527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-753846381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6072452731/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5988685453/10000000000) := imul_px (-6072452731/10000000000) (-5988685453/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1038989671/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-916109579/10000000000) := imul_px (-1038989671/10000000000) (-916109579/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3927547269/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4011314547/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1038989671/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-916109579/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (7771034023887283583/512000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2738281/1048576) (2768791/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2689/1024) (15255/1048576) (by norm_num) hx3
  have hc3r : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431361849/500000000) := cos_encl2 _ (2689/1024) (isub (-8771624557/10000000000) (-431361849/500000000) (imul_py (-8699891109/10000000000) (-2174742607/2500000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-8966681/1250000000) (8966681/1250000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5057277993/10000000000) := sin_encl2 _ (2689/1024) (iadd (480361891/1000000000) (5057277993/10000000000) (imul_nn (4930187551/10000000000) (616338669/1250000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-126568641/10000000000) (126568641/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-431361849/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5057277993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-405139219/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3916883827/10000000000) := imul_px (-405139219/1000000000) (-3916883827/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2180908819/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (291978647/1250000000) := imul_nn (2180908819/10000000000) (291978647/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-123844921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (36887/3906250) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (285479787/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1419719597/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (9805953163374949413/512000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317035/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (657/2048) (19349/1048576) (by norm_num) hx4
  have hc4r : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9548018243/10000000000) := cos_encl2 _ (657/2048) (isub (9430030407/10000000000) (9548018243/10000000000) (imul_nn (4744108251/5000000000) (2372458037/2500000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-11637219/2000000000) (11637219/2000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (665675679/2000000000) := sin_encl2 _ (657/2048) (iadd (1488808277/5000000000) (665675679/2000000000) (imul_nn (788182263/2500000000) (3153265897/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-87556249/5000000000) (87556249/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9548018243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (665675679/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (696325457/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1801191927/5000000000) := imul_nn (696325457/2000000000) (1801191927/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (219870999/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (627884043/5000000000) := imul_nn (219870999/2000000000) (627884043/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (839445591/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1848407287/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2241274143/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2675487683/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (22768718147192013549/1024000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774985/524288) (1797239/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6977/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592755091/10000000000) := cos_encl2 _ (6977/2048) (isub (-1941231701/2000000000) (-9592755091/10000000000) (imul_py (-1930108699/2000000000) (-9648370101/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-5561501/1000000000) (5561501/1000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-241509379/1000000000) := sin_encl2 _ (6977/2048) (iadd (-35316403/125000000) (-241509379/1000000000) (imul_py (-163781131/625000000) (-1309953967/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-3200221/156250000) (3200221/156250000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592755091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241509379/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1565144047/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-75422073/250000000) := imul_px (-1565144047/5000000000) (-75422073/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-911178327/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-75953729/1000000000) := imul_px (-911178327/10000000000) (-75953729/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (22749427/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (339965827/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (166261977/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1915950393/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (25348021211156080787/1024000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6191179/1048576) (6241205/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12141/2048) (25013/1048576) (by norm_num) hx6
  have hc6r : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891900289/2000000000) := cos_encl2 _ (12141/2048) (isub (9291020201/10000000000) (1891900289/2000000000) (imul_nn (4686963471/5000000000) (586037169/625000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-82906741/10000000000) (82906741/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3250892919/10000000000) := sin_encl2 _ (12141/2048) (iadd (-231201571/625000000) (-3250892919/10000000000) (imul_py (-434444181/1250000000) (-3474564607/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-27958961/1250000000) (27958961/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891900289/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3250892919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1281554219/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2683680757/10000000000) := imul_nn (1281554219/5000000000) (2683680757/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-104947807/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-896821973/10000000000) := imul_px (-104947807/1000000000) (-896821973/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (697650677/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3363612411/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (140308873/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (50956421/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835613/1048576) (1889699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1819/1024) (27043/1048576) (by norm_num) hx7
  have hc7r : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894054783/5000000000) := cos_encl2 _ (1819/1024) (isub (-2293732259/10000000000) (-894054783/5000000000) (imul_py (-1020630171/5000000000) (-2040581483/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-252471917/10000000000) (252471917/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842090709/10000000000) := sin_encl2 _ (1819/1024) (iadd (9733545969/10000000000) (9842090709/10000000000) (imul_nn (611636907/625000000) (4894723083/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-52644543/10000000000) (52644543/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-894054783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9842090709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-291946577/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-441549731/10000000000) := imul_px (-291946577/5000000000) (-441549731/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (480713787/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2505405483/10000000000) := imul_nn (480713787/2000000000) (2505405483/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1103354777/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (73051567/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2684186681/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3524533903/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770283/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1855/512) (28757/1048576) (by norm_num) hx8
  have hc8r : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746579153/2000000000) := cos_encl2 _ (1855/512) (isub (-1123777531/1250000000) (-1746579153/2000000000) (imul_py (-110790307/125000000) (-8859891453/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-15874461/1250000000) (15874461/1250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87717441/200000000) := sin_encl2 _ (1855/512) (iadd (-487375801/1000000000) (-87717441/200000000) (imul_py (-4630685739/10000000000) (-4628944321/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-243072271/10000000000) (243072271/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1746579153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-87717441/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-520865419/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1959124491/10000000000) := imul_px (-520865419/2500000000) (-1959124491/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-225896313/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-983919833/10000000000) := imul_px (-225896313/2000000000) (-983919833/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (61623939/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (962938189/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (388676279/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (254061407/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (7771034023890565687/256000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476563/1048576) (5537581/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2689/512) (30509/1048576) (by norm_num) hx9
  have hc9r : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5387242149/10000000000) := cos_encl2 _ (2689/512) (isub (4885825323/10000000000) (5387242149/10000000000) (imul_nn (5135446413/10000000000) (5137621059/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-24962109/1000000000) (24962109/1000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8426213021/10000000000) := sin_encl2 _ (2689/512) (iadd (-272775291/312500000) (-8426213021/10000000000) (imul_py (-8579326889/10000000000) (-2143923861/2500000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-149482423/10000000000) (149482423/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5387242149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8426213021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (503553723/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1149251541/10000000000) := imul_nn (503553723/5000000000) (1149251541/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1862102589/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1736881963/10000000000) := imul_px (-1862102589/10000000000) (-1736881963/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (282588831/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (211218973/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-307397473/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (803732107/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (3257467131057352717/102400000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (478455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (109/256) (31991/1048576) (by norm_num) hx10
  have hc10r : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (923317533/1000000000) := cos_encl2 _ (109/256) (isub (2244228197/2500000000) (923317533/1000000000) (imul_nn (1137865603/1250000000) (4553581647/5000000000) pt54.1 hd10.1 (by norm_num)) (imul_px (-31503009/2500000000) (31503009/2500000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4408174449/10000000000) := sin_encl2 _ (109/256) (iadd (3850551397/10000000000) (4408174449/10000000000) (imul_nn (4128401797/10000000000) (4130324049/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-347313/12500000) (347313/12500000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (923317533/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4408174449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (343088941/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (45726331/250000000) := imul_nn (343088941/2000000000) (45726331/250000000) hp10 hc10 (by norm_num)
  have hi10 : (367910893/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (436620419/5000000000) := imul_nn (367910893/5000000000) (436620419/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2845800029/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (394124297/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (428424313/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (335394589/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (16961512212132649399/512000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (930759/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3571/2048) (16583/524288) (by norm_num) hx11
  have hc11r : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70376131/500000000) := cos_encl2 _ (3571/2048) (isub (-2031547069/10000000000) (-70376131/500000000) (imul_py (-1719965021/10000000000) (-429776167/2500000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-9736939/312500000) (9736939/312500000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (154771521/156250000) := sin_encl2 _ (3571/2048) (iadd (9791646259/10000000000) (154771521/156250000) (imul_nn (307689/312500) (9850975603/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-54401741/10000000000) (54401741/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-70376131/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (154771521/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-94088831/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-62790519/2500000000) := imul_px (-94088831/2500000000) (-62790519/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (873623687/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (367005181/2000000000) := imul_nn (873623687/5000000000) (367005181/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (493888941/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1845040447/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2175671687/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (70239977/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-547746383/5000000000) (-694531323/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (15028919607/5000000000) (48612374707/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-1034977141/2500000000) (-690695709/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6205609471/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (11288765137/2500000000) := iadd (6205609471/2500000000) (11288765137/2500000000) (iadd (1810146653/625000000) (5989730423/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34116439689/10000000000) (12769337547/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1042624659/10000000000) (-611907661/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (9609860557/5000000000) (4037056991/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (2908612479/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (32900253733/10000000000) := isub (2908612479/2000000000) (32900253733/10000000000) (isub (694566947/200000000) (52119974847/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (70639333/10000000000) (111730487/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (12069486621/5000000000) (12700027919/5000000000) hT hi11 (by norm_num)
  have hY := iadd (968384503/400000000) (1020471453/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1302358487/2500000000) (-3469912001/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-136193329/2500000000) (-491413323/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-7548833/16000000) (-585027737/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918087196351/10000000000) (-477659628391/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (11225036621/2000000000) (60557861329/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (9597598711/2000000000) (2887529313/400000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9806457879/10000000000) (1111252443/1000000000) hwi hi11 (by norm_num)
  have hZ := iadd (28897225717/5000000000) (16660151451/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2279127353/10000000000) (-5638607/40000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-43996746167/1250000000) (-83458953137/2500000000) hw hi11 (by norm_num)
  have hZI := isub (66311337039/2000000000) (175282158793/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6252190737/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (8420330151/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9258712403/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (37915054331/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6252190737/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9258712403/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (45/64) (23/32) (7087/512) (388509/2097152) (6252190737/5000000000) (9258712403/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (122340477368665971/12800000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433499/1048576) (3452901/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6725/2048) (9701/1048576) (by norm_num) hx2
  have hc2r : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885683641/10000000000) := cos_encl2 _ (6725/2048) (isub (-1982462339/2000000000) (-9885683641/10000000000) (imul_py (-2474802373/2500000000) (-2474696461/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-13102203/10000000000) (13102203/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16557077/125000000) := sin_encl2 _ (6725/2048) (iadd (-376948429/2500000000) (-16557077/125000000) (imul_py (-1416210243/10000000000) (-1416149633/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-91583473/10000000000) (91583473/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1982462339/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885683641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-376948429/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-16557077/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6022956653/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1175612259/2000000000) := imul_px (-6022956653/10000000000) (-1175612259/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-916171371/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-787591567/10000000000) := imul_px (-916171371/10000000000) (-787591567/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3977043347/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (824387741/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-916171371/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-787591567/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (193905068949756917/12800000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2738749/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5319/2048) (15421/1048576) (by norm_num) hx3
  have hc3r : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8477159583/10000000000) := cos_encl2 _ (5319/2048) (isub (-4315211701/5000000000) (-8477159583/10000000000) (imul_py (-8554254031/10000000000) (-4276664477/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-76169371/10000000000) (76169371/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5305064463/10000000000) := sin_encl2 _ (5319/2048) (iadd (5052896181/10000000000) (5305064463/10000000000) (imul_nn (5178700273/10000000000) (5179260371/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-31451023/2500000000) (31451023/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4315211701/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8477159583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5052896181/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5305064463/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3918333079/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-37188553/100000000) := imul_px (-3918333079/10000000000) (-37188553/100000000) hp3 hc3 (by norm_num)
  have hi3 : (2216661083/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (481714711/2000000000) := imul_nn (2216661083/10000000000) (481714711/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (14677567/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (80616681/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (81280607/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (405245497/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (244680954737496087/12800000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (278563/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (291/1024) (19421/1048576) (by norm_num) hx4
  have hc4r : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9650847887/10000000000) := cos_encl2 _ (291/1024) (isub (4772672523/5000000000) (9650847887/10000000000) (imul_nn (1919454653/2000000000) (2399729917/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-51928219/10000000000) (51928219/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981485901/10000000000) := sin_encl2 _ (291/1024) (iadd (328179487/1250000000) (2981485901/10000000000) (imul_nn (2803220453/10000000000) (87615667/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-177784557/10000000000) (177784557/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4772672523/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9650847887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (328179487/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981485901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (26998301/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1781578691/5000000000) := imul_nn (26998301/80000000) (1781578691/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (185646271/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1100784473/10000000000) := imul_nn (185646271/2000000000) (1100784473/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3433497893/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3966240787/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2228721067/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2721766461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (568131583088907951/25600000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (876345/262144) (887495/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3445/1024) (5575/262144) (by norm_num) hx5
  have hc5r : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703954361/10000000000) := cos_encl2 _ (3445/1024) (isub (-9800087403/10000000000) (-9703954361/10000000000) (imul_py (-390124947/400000000) (-9750918089/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2935233/625000000) (2935233/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2000379209/10000000000) := sin_encl2 _ (3445/1024) (iadd (-1207858369/5000000000) (-2000379209/10000000000) (imul_py (-552074417/2500000000) (-2207798279/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-20741907/1000000000) (20741907/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9800087403/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703954361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1207858369/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2000379209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-154104551/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-725539397/2500000000) := imul_px (-154104551/500000000) (-725539397/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-30389357/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-18695393/312500000) := imul_px (-30389357/400000000) (-18695393/312500000) hp5 hs5 (by norm_num)
  have hS5 : (351406873/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1064083199/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (734493571/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (424702777/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (632491092637173713/25600000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6191415/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3011/512) (24887/1048576) (by norm_num) hx6
  have hc6r : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (185889211/200000000) := cos_encl2 _ (3011/512) (isub (9106002661/10000000000) (185889211/200000000) (imul_nn (9198935783/10000000000) (2300381857/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-46466561/5000000000) (46466561/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-231006461/625000000) := sin_encl2 _ (3011/512) (iadd (-4133986031/10000000000) (-231006461/625000000) (imul_py (-31324769/80000000) (-1957246641/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-109194953/5000000000) (109194953/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9106002661/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (185889211/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133986031/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-231006461/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2375275939/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (320507537/1250000000) := imul_nn (2375275939/10000000000) (320507537/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1140441599/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-964118477/10000000000) := imul_px (-1140441599/10000000000) (-964118477/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (681670703/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (725628699/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (328545543/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (72462213/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (686906282616195787/25600000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1781893/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3533/2048) (27003/1048576) (by norm_num) hx7
  have hc7r : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1281926947/10000000000) := cos_encl2 _ (3533/2048) (isub (-27989981/156250000) (-1281926947/10000000000) (imul_py (-192112209/1250000000) (-1536388059/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31807639/1250000000) (31807639/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960384899/5000000000) := sin_encl2 _ (3533/2048) (iadd (9838336761/10000000000) (4960384899/5000000000) (imul_nn (4938957527/5000000000) (1976238301/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-39578293/10000000000) (39578293/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27989981/156250000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1281926947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838336761/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4960384899/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-55294077/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-148939357/5000000000) := imul_px (-55294077/1250000000) (-148939357/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (91444559/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (306225539/1250000000) := imul_nn (91444559/400000000) (306225539/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (571082549/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3330264781/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1307329759/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (90229993/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (734042864212652053/25600000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3770589/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1827/512) (28893/1048576) (by norm_num) hx8
  have hc8r : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8985576483/10000000000) := cos_encl2 _ (1827/512) (isub (-4608572431/5000000000) (-8985576483/10000000000) (imul_py (-2275772139/2500000000) (-9099632789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-57028153/5000000000) (57028153/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886894343/10000000000) := sin_encl2 _ (1827/512) (iadd (-878025611/2000000000) (-3886894343/10000000000) (imul_py (-4139296891/10000000000) (-4137725507/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-62707791/2500000000) (62707791/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4608572431/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8985576483/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-878025611/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886894343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2067762941/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-944491793/5000000000) := imul_px (-2067762941/10000000000) (-944491793/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-123109491/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-81711837/1000000000) := imul_px (-123109491/1250000000) (-81711837/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (43313451/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (288256239/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (162978359/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (55841627/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (193905068949838813/6400000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1353929/262144) (1369143/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10637/2048) (7607/262144) (by norm_num) hx9
  have hc9r : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (977584247/2000000000) := cos_encl2 _ (10637/2048) (isub (437157951/1000000000) (977584247/2000000000) (imul_nn (2314387763/5000000000) (4630725219/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-16074751/625000000) (16074751/625000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090636997/1250000000) := sin_encl2 _ (10637/2048) (iadd (-449879009/500000000) (-1090636997/1250000000) (imul_py (-8863203933/10000000000) (-8859472223/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-134376247/10000000000) (134376247/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (437157951/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (977584247/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-449879009/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1090636997/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (841310159/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1007540931/10000000000) := imul_nn (841310159/10000000000) (1007540931/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-927329827/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-839572043/5000000000) := imul_px (-927329827/5000000000) (-839572043/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (528938707/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1224411063/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7027377/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (69558579/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (81281253782656783/2560000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (87611/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (747/2048) (8005/262144) (by norm_num) hx10
  have hc10r : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9451071561/10000000000) := cos_encl2 _ (747/2048) (isub (9228859979/10000000000) (9451071561/10000000000) (imul_nn (1167223489/1250000000) (2335535907/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-108927933/10000000000) (108927933/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1926199409/5000000000) := sin_encl2 _ (747/2048) (iadd (3280180097/10000000000) (1926199409/5000000000) (imul_nn (3565457883/10000000000) (445890129/1250000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-142638893/5000000000) (142638893/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228859979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9451071561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3280180097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1926199409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (41028691/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (112878561/625000000) := imul_nn (41028691/250000000) (112878561/625000000) hp10 hc10 (by norm_num)
  have hi10 : (583307129/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (736175969/10000000000) := imul_nn (583307129/10000000000) (736175969/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1349512527/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2127439551/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (71686213/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1849113233/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (423228515648747101/12800000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (864193/524288) (897599/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3441/2048) (16703/524288) (by norm_num) hx11
  have hc11r : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774380283/10000000000) := cos_encl2 _ (3441/2048) (isub (-1408295439/10000000000) (-774380283/10000000000) (imul_py (-8528241/78125000) (-545530437/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-316680591/10000000000) (316680591/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987508721/5000000000) := sin_encl2 _ (3441/2048) (iadd (9900418663/10000000000) (4987508721/5000000000) (imul_nn (4967597907/5000000000) (9940240291/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-34777151/10000000000) (34777151/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1408295439/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-774380283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9900418663/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4987508721/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-628251/25000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-16025789/1250000000) := imul_px (-628251/25000000) (-16025789/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1639112203/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1779971589/10000000000) := imul_nn (1639112203/10000000000) (1779971589/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1223862327/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (412667279/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (499385817/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1814542411/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1160626723/10000000000) (-611931163/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (3443031121/1250000000) (50137366189/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (-6910761/25000000) (-176283679/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (4723863569/2000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (24057582797/5000000000) := iadd (4723863569/2000000000) (24057582797/5000000000) (iadd (5276724449/2000000000) (24762717513/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8437957059/2500000000) (28505878887/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1020680107/10000000000) (-499385817/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (18030234233/10000000000) (19579687479/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (7335763287/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (39064652/9765625) := isub (7335763287/5000000000) (39064652/9765625) (isub (34251214053/10000000000) (58032437881/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (16025789/5000000000) (35339119/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (22601820611/10000000000) (12295536167/5000000000) hT hi11 (by norm_num)
  have hY := iadd (22633872189/10000000000) (6165437643/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3471823007/10000000000) (-1767844849/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-50061701/1000000000) (-8195561/200000000) hM hi11 (by norm_num)
  have hYI := isub (-3062044957/10000000000) (-1267227839/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910770349503/10000000000) (-1903179321289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (60327148437/10000000000) (34538574219/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4879992037/2000000000) (24008867657/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9888296517/10000000000) (12295536167/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (17144128351/5000000000) (60313271481/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-108494469/625000000) (-773432121/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-170055846761/5000000000) (-155976222501/5000000000) hw hi11 (by norm_num)
  have hZI := isub (155108266749/5000000000) (339338261401/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11548202079/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (582111691/156250000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8827632873/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (11025992633/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11548202079/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8827632873/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (23/32) (3/4) (14147/1024) (187111/1048576) (11548202079/10000000000) (8827632873/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (4902976581684185529/512000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452897/1048576) (3472415/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6763/2048) (9759/1048576) (by norm_num) hx2
  have hc2r : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9855914527/10000000000) := cos_encl2 _ (6763/2048) (isub (-154470583/156250000) (-9855914527/10000000000) (imul_py (-4935614839/5000000000) (-9870802161/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-7443817/5000000000) (7443817/5000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-753846381/5000000000) := sin_encl2 _ (6763/2048) (iadd (-169150329/1000000000) (-753846381/5000000000) (imul_py (-799816333/5000000000) (-799781693/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-2870957/312500000) (2870957/312500000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154470583/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9855914527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-169150329/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-753846381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3003520161/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2930180239/5000000000) := imul_px (-3003520161/5000000000) (-2930180239/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-256949421/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-896479271/10000000000) := imul_px (-256949421/2500000000) (-896479271/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1996479839/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2069819761/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-256949421/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-896479271/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (7771034023887283583/512000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2738281/1048576) (2768791/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2689/1024) (15255/1048576) (by norm_num) hx3
  have hc3r : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-431361849/500000000) := cos_encl2 _ (2689/1024) (isub (-8771624557/10000000000) (-431361849/500000000) (imul_py (-8699891109/10000000000) (-2174742607/2500000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-8966681/1250000000) (8966681/1250000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5057277993/10000000000) := sin_encl2 _ (2689/1024) (iadd (480361891/1000000000) (5057277993/10000000000) (imul_nn (4930187551/10000000000) (616338669/1250000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-126568641/10000000000) (126568641/10000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771624557/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-431361849/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (480361891/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5057277993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3982440381/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3784692933/10000000000) := imul_px (-3982440381/10000000000) (-3784692933/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1053652669/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (574018757/2500000000) := imul_nn (1053652669/5000000000) (574018757/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (10519297/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (354946589/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (539753827/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1399595757/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (9805953163374949413/512000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317035/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (657/2048) (19349/1048576) (by norm_num) hx4
  have hc4r : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9548018243/10000000000) := cos_encl2 _ (657/2048) (isub (9430030407/10000000000) (9548018243/10000000000) (imul_nn (4744108251/5000000000) (2372458037/2500000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-11637219/2000000000) (11637219/2000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (665675679/2000000000) := sin_encl2 _ (657/2048) (iadd (1488808277/5000000000) (665675679/2000000000) (imul_nn (788182263/2500000000) (3153265897/10000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-87556249/5000000000) (87556249/5000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9430030407/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9548018243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1488808277/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (665675679/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3334017761/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (440648999/1250000000) := imul_nn (3334017761/10000000000) (440648999/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (526372983/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (614429747/5000000000) := imul_nn (526372983/5000000000) (614429747/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1672268529/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3880138581/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (106612681/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2628455251/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (22768718147192013549/1024000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1774985/524288) (1797239/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6977/2048) (11127/524288) (by norm_num) hx5
  have hc5r : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592755091/10000000000) := cos_encl2 _ (6977/2048) (isub (-1941231701/2000000000) (-9592755091/10000000000) (imul_py (-1930108699/2000000000) (-9648370101/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-5561501/1000000000) (5561501/1000000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-241509379/1000000000) := sin_encl2 _ (6977/2048) (iadd (-35316403/125000000) (-241509379/1000000000) (imul_py (-163781131/625000000) (-1309953967/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-3200221/156250000) (3200221/156250000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941231701/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592755091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-35316403/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-241509379/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3052550731/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-717225317/2500000000) := imul_px (-3052550731/10000000000) (-717225317/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-444275093/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-722281093/10000000000) := imul_px (-444275093/5000000000) (-722281093/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (291986327/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1011237313/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (621851717/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (953087079/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (25348021211156080787/1024000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6191179/1048576) (6241205/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12141/2048) (25013/1048576) (by norm_num) hx6
  have hc6r : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891900289/2000000000) := cos_encl2 _ (12141/2048) (isub (9291020201/10000000000) (1891900289/2000000000) (imul_nn (4686963471/5000000000) (586037169/625000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-82906741/10000000000) (82906741/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3250892919/10000000000) := sin_encl2 _ (12141/2048) (iadd (-231201571/625000000) (-3250892919/10000000000) (imul_py (-434444181/1250000000) (-3474564607/10000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-27958961/1250000000) (27958961/1250000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9291020201/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1891900289/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-231201571/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3250892919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2423537259/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2609590083/10000000000) := imul_nn (2423537259/10000000000) (2609590083/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1020504229/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-52999159/625000000) := imul_px (-1020504229/10000000000) (-52999159/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1357761793/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (905206849/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (44639841/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (529093807/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835613/1048576) (1889699/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1819/1024) (27043/1048576) (by norm_num) hx7
  have hc7r : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894054783/5000000000) := cos_encl2 _ (1819/1024) (isub (-2293732259/10000000000) (-894054783/5000000000) (imul_py (-1020630171/5000000000) (-2040581483/10000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-252471917/10000000000) (252471917/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842090709/10000000000) := sin_encl2 _ (1819/1024) (iadd (9733545969/10000000000) (9842090709/10000000000) (imul_nn (611636907/625000000) (4894723083/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_nx (-52644543/10000000000) (52644543/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2293732259/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-894054783/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9733545969/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9842090709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-283203587/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-415499323/10000000000) := imul_px (-283203587/5000000000) (-415499323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (452352791/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (121518777/500000000) := imul_nn (452352791/2000000000) (121518777/500000000) hp7 hs7 (by norm_num)
  have hS7 : (537279103/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3205328073/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (62124079/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1744281577/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770283/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1855/512) (28757/1048576) (by norm_num) hx8
  have hc8r : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746579153/2000000000) := cos_encl2 _ (1855/512) (isub (-1123777531/1250000000) (-1746579153/2000000000) (imul_py (-110790307/125000000) (-8859891453/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-15874461/1250000000) (15874461/1250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87717441/200000000) := sin_encl2 _ (1855/512) (iadd (-487375801/1000000000) (-87717441/200000000) (imul_py (-4630685739/10000000000) (-4628944321/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-243072271/10000000000) (243072271/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1123777531/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1746579153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-487375801/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-87717441/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-252106869/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1835864041/10000000000) := imul_px (-252106869/1250000000) (-1835864041/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1093372877/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-461007723/5000000000) := imul_px (-1093372877/10000000000) (-461007723/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (6613073/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (42795751/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1391590283/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (641636927/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (7771034023890565687/256000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476563/1048576) (5537581/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2689/512) (30509/1048576) (by norm_num) hx9
  have hc9r : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5387242149/10000000000) := cos_encl2 _ (2689/512) (isub (4885825323/10000000000) (5387242149/10000000000) (imul_nn (5135446413/10000000000) (5137621059/10000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-24962109/1000000000) (24962109/1000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8426213021/10000000000) := sin_encl2 _ (2689/512) (iadd (-272775291/312500000) (-8426213021/10000000000) (imul_py (-8579326889/10000000000) (-2143923861/2500000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-149482423/10000000000) (149482423/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885825323/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5387242149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-272775291/312500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8426213021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (117534591/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (111046531/1000000000) := imul_nn (117534591/1250000000) (111046531/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-89962913/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1621624083/10000000000) := imul_px (-89962913/500000000) (-1621624083/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (268134547/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1239964671/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-407667977/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7559389/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (3257467131057352717/102400000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (478455/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (109/256) (31991/1048576) (by norm_num) hx10
  have hc10r : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (923317533/1000000000) := cos_encl2 _ (109/256) (isub (2244228197/2500000000) (923317533/1000000000) (imul_nn (1137865603/1250000000) (4553581647/5000000000) pt54.1 hd10.1 (by norm_num)) (imul_px (-31503009/2500000000) (31503009/2500000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4408174449/10000000000) := sin_encl2 _ (109/256) (iadd (3850551397/10000000000) (4408174449/10000000000) (imul_nn (4128401797/10000000000) (4130324049/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-347313/12500000) (347313/12500000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244228197/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (923317533/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3850551397/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4408174449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1596344431/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1764417993/10000000000) := imul_nn (1596344431/10000000000) (1764417993/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (684734989/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (33695287/400000000) := imul_nn (684734989/10000000000) (33695287/400000000) hp10 hs10 (by norm_num)
  have hS10 : (2668882619/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (848869467/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (69266753/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (8936529/50000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (16961512212132649399/512000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (930759/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3571/2048) (16583/524288) (by norm_num) hx11
  have hc11r : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70376131/500000000) := cos_encl2 _ (3571/2048) (isub (-2031547069/10000000000) (-70376131/500000000) (imul_py (-1719965021/10000000000) (-429776167/2500000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-9736939/312500000) (9736939/312500000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (154771521/156250000) := sin_encl2 _ (3571/2048) (iadd (9791646259/10000000000) (154771521/156250000) (imul_nn (307689/312500) (9850975603/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-54401741/10000000000) (54401741/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2031547069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-70376131/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9791646259/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (154771521/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-362515263/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-233029287/10000000000) := imul_px (-362515263/10000000000) (-233029287/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (101318991/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (441886201/2500000000) := imul_nn (101318991/625000000) (441886201/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (576591839/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (125353689/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (474542717/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (888712651/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055447/1048576) (3124393/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6035/2048) (34473/1048576) (by norm_num) hx12
  have hc12r : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948377863/2000000000) := cos_encl2 _ (6035/2048) (isub (-4937238771/5000000000) (-1948377863/2000000000) (imul_py (-2452708599/2500000000) (-9805532461/10000000000) pt60.1 hd12.1 (by norm_num)) (imul_px (-31821573/5000000000) (31821573/5000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (451678911/2000000000) := sin_encl2 _ (6035/2048) (iadd (322453223/2000000000) (451678911/2000000000) (imul_nn (1934807251/10000000000) (1935853419/10000000000) pt60.2 hd12.1 (by norm_num)) (imul_nx (-20158821/625000000) (20158821/625000000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4937238771/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1948377863/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (322453223/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (451678911/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1655209397/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-755486651/5000000000) := imul_px (-1655209397/10000000000) (-755486651/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (31257939/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (37856341/1000000000) := imul_nn (31257939/1250000000) (37856341/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (651157959/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1250172373/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (107411719/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1966707007/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (36286338559995094053/1024000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4215101/1048576) (4286147/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4151/1024) (35523/1048576) (by norm_num) hx13
  have hc13r : (-6388622767/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5849304543/10000000000) := cos_encl2 _ (4151/1024) (isub (-6388622767/10000000000) (-5849304543/10000000000) (imul_py (-6120719807/10000000000) (-6117207503/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-3348787/125000000) (3348787/125000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8115374459/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7696128719/10000000000) := sin_encl2 _ (4151/1024) (iadd (-8115374459/10000000000) (-7696128719/10000000000) (imul_py (-988502569/1250000000) (-3951741313/5000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-207353907/10000000000) (207353907/10000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6388622767/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5849304543/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8115374459/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7696128719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1011022617/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-85437063/1000000000) := imul_px (-1011022617/10000000000) (-85437063/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-642143653/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-224824893/2000000000) := imul_px (-642143653/5000000000) (-224824893/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-179932329/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (411493529/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (431973537/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2809289549/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-462930221/10000000000) (3162873/312500000) hM hS13 (by norm_num)
  have e2 := imul_nn (5967900027/5000000000) (38885615301/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-13143294021/10000000000) (-1110681819/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (-417606047/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (27880009047/10000000000) := iadd (-417606047/2500000000) (27880009047/10000000000) (iadd (11472869833/10000000000) (38986827237/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4981173499/10000000000) (1423952461/625000000) hT hS13 (by norm_num)
  have f2 := imul_py (-395056343/5000000000) (-13499173/625000000) hM hI13 (by norm_num)
  have f3 := icmul (-8347867489/5000000000) (-2922723609/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (4924215657/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (125840897/31250000) := isub (4924215657/5000000000) (125840897/31250000) (isub (-4765186731/10000000000) (11786676031/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (213592657/10000000000) (8885941/312500000) hM hr13 (by norm_num)
  have u2 := imul_px (-17776844019/10000000000) (-7765131253/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-8781625681/5000000000) (-7622956197/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13994369701/10000000000) (-2360699473/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (70257779/2500000000) (72241161/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-7177787753/5000000000) (-12084528481/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-119878923893/625000000) (-955228924751/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30221252441/5000000000) (7087/1024) hT h2s (by norm_num)
  have g1 := imul_nx (81611953823/5000000000) (48480121343/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-888842201/1000000000) (-3397244923/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (38583871409/2500000000) (93562997763/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6997184851/10000000000) (-5164030097/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (214759240797/10000000000) (246334368341/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-31666444149/1250000000) (-109961635447/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1388372409/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (37861160341/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14266775341/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (11509277559/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1388372409/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14266775341/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (23/32) (3/4) (7087/512) (2655055/16777216) (1388372409/2000000000) (14266775341/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (2456167034310866109/256000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3471971/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (425/128) (9629/1048576) (by norm_num) hx2
  have hc2r : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38374927/39062500) := cos_encl2 _ (425/128) (isub (-9857045211/10000000000) (-38374927/39062500) (imul_py (-123009009/125000000) (-9840305803/10000000000) pt88.1 hd2.1 (by norm_num)) (imul_nx (-16324491/10000000000) (16324491/10000000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-421814489/2500000000) := sin_encl2 _ (425/128) (iadd (-1868066211/10000000000) (-421814489/2500000000) (imul_py (-1777699561/10000000000) (-888812303/5000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-1807333/200000000) (1807333/200000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-38374927/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-421814489/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6120525841/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-37714271/62500000) := imul_px (-6120525841/10000000000) (-37714271/62500000) hp2 hc2 (by norm_num)
  have hi2 : (-1159936601/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-129547689/1250000000) := imul_px (-1159936601/10000000000) (-129547689/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3879474159/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (24785729/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1159936601/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-129547689/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (3892932644892145243/256000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2768453/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5437/2048) (15291/1048576) (by norm_num) hx3
  have hc3r : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8769150061/10000000000) := cos_encl2 _ (5437/2048) (isub (-1113315859/1250000000) (-8769150061/10000000000) (imul_py (-8838308341/10000000000) (-552335537/625000000) pt89.1 hd3.1 (by norm_num)) (imul_px (-68218531/10000000000) (68218531/10000000000) pt89.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4806952263/10000000000) := sin_encl2 _ (5437/2048) (iadd (4548683227/10000000000) (4806952263/10000000000) (imul_nn (4677569043/10000000000) (4678066447/10000000000) pt89.2 hd3.1 (by norm_num)) (imul_nx (-16110727/1250000000) (16110727/1250000000) pt89.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8769150061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4806952263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4184924921/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1012561667/2500000000) := imul_px (-4184924921/10000000000) (-1012561667/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1050460361/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2258650831/10000000000) := imul_nn (1050460361/5000000000) (2258650831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-152725381/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-21132507/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (940984121/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1222269319/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (4912334068625027673/256000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355507/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (183/512) (19277/1048576) (by norm_num) hx4
  have hc4r : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (589521089/625000000) := cos_encl2 _ (183/512) (isub (581382369/625000000) (589521089/625000000) (imul_nn (4683218067/5000000000) (4684009597/5000000000) pt90.1 hd4.1 (by norm_num)) (imul_px (-6431823/1000000000) (6431823/1000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670823539/10000000000) := sin_encl2 _ (183/512) (iadd (3325789373/10000000000) (3670823539/10000000000) (imul_nn (3498010849/10000000000) (3498602063/10000000000) pt90.2 hd4.1 (by norm_num)) (imul_px (-43055369/2500000000) (43055369/2500000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (589521089/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3670823539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (438700629/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3636664889/10000000000) := imul_nn (438700629/1250000000) (3636664889/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1254790279/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1415296599/10000000000) := imul_nn (1254790279/10000000000) (1415296599/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (320415427/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3552134861/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1372359/6250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1318782959/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (11406086485413854529/512000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1797235/524288) (1819533/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (883/256) (11149/524288) (by norm_num) hx5
  have hc5r : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946400591/1000000000) := cos_encl2 _ (883/256) (isub (-1199367567/1250000000) (-946400591/1000000000) (imul_py (-74457427/78125000) (-952839579/1000000000) pt91.1 hd5.1 (by norm_num)) (imul_nx (-1609747/250000000) (1609747/250000000) pt91.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824618237/10000000000) := sin_encl2 _ (883/256) (iadd (-646127551/2000000000) (-2824618237/10000000000) (imul_py (-302797031/1000000000) (-1513642841/5000000000) pt91.2 hd5.1 (by norm_num)) (imul_nx (-40533489/2000000000) (40533489/2000000000) pt91.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-946400591/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2824618237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-793305841/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-763047441/2500000000) := imul_px (-793305841/2500000000) (-763047441/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-66776959/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-182190733/2000000000) := imul_px (-66776959/625000000) (-182190733/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (15465453/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (499945097/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (70458941/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1726612253/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (12698199358412606527/512000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (780053/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12237/2048) (3115/131072) (by norm_num) hx6
  have hc6r : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (384048721/400000000) := cos_encl2 _ (12237/2048) (isub (9454395067/10000000000) (384048721/400000000) (imul_nn (297701907/312500000) (2382288017/2500000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-72065957/10000000000) (72065957/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-701261709/2500000000) := sin_encl2 _ (12237/2048) (iadd (-325883453/1000000000) (-701261709/2500000000) (imul_py (-379046107/1250000000) (-303151251/1000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-113232837/5000000000) (113232837/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (384048721/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-701261709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (5238729/19531250) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (175076403/625000000) := imul_nn (5238729/19531250) (175076403/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-475393873/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-39789847/500000000) := imul_px (-475393873/5000000000) (-39789847/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1356580077/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (660233509/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17655531/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (930815313/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (13790665226348383973/512000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (472333/262144) (485875/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3743/2048) (6771/262144) (by norm_num) hx7
  have hc7r : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2289590757/10000000000) := cos_encl2 _ (3743/2048) (isub (-1395039537/5000000000) (-2289590757/10000000000) (imul_py (-1270129301/5000000000) (-2539411229/10000000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-31227559/1250000000) (31227559/1250000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737587409/10000000000) := sin_encl2 _ (3743/2048) (iadd (480156739/500000000) (9737587409/10000000000) (imul_nn (9668747921/10000000000) (2417993567/2500000000) pt93.2 hd7.1 (by norm_num)) (imul_nx (-65613141/10000000000) (65613141/10000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2289590757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9737587409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-366084943/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-9106847/156250000) := imul_px (-366084943/5000000000) (-9106847/156250000) hp7 hc7 (by norm_num)
  have hi7 : (2444573929/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2555328389/10000000000) := imul_nn (2444573929/10000000000) (2555328389/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (495247567/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2718329337/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2621129239/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1743071851/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (14737002205878371387/512000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913739/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/512) (14453/524288) (by norm_num) hx8
  have hc8r : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452775109/10000000000) := cos_encl2 _ (1883/512) (isub (-873767781/1000000000) (-8452775109/10000000000) (imul_py (-8596859723/10000000000) (-2148398299/2500000000) pt94.1 hd8.1 (by norm_num)) (imul_nx (-140818087/10000000000) (140818087/10000000000) pt94.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869299123/10000000000) := sin_encl2 _ (1883/512) (iadd (-2672608899/5000000000) (-4869299123/10000000000) (imul_py (-5108228941/10000000000) (-255314399/500000000) pt94.2 hd8.1 (by norm_num)) (imul_nx (-236988857/10000000000) (236988857/10000000000) pt94.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452775109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869299123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-130738041/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-61215861/312500000) := imul_px (-130738041/625000000) (-61215861/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-255930079/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-141055847/1250000000) := imul_px (-255930079/2000000000) (-141055847/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-27704597/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (151884357/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (335369711/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1178848463/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (3892932644893789427/128000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2768453/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5437/1024) (15291/524288) (by norm_num) hx9
  have hc9r : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5864313429/10000000000) := cos_encl2 _ (5437/1024) (isub (2689786371/5000000000) (5864313429/10000000000) (imul_nn (2810373653/5000000000) (1124627773/2000000000) pt95.1 hd9.1 (by norm_num)) (imul_nx (-60293641/2500000000) (60293641/2500000000) pt95.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324068857/400000000) := sin_encl2 _ (5437/1024) (iadd (-8433239091/10000000000) (-324068857/400000000) (imul_py (-8269238739/10000000000) (-8265721777/10000000000) pt95.2 hd9.1 (by norm_num)) (imul_px (-5125011/312500000) (5125011/312500000) pt95.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5864313429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-324068857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (229522767/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (40459991/312500000) := imul_nn (229522767/2000000000) (40459991/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-1861885627/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-864162271/5000000000) := imul_px (-1861885627/10000000000) (-864162271/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1036795447/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2054141497/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-520406783/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (19667887/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (1631842055404217057/51200000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (29881/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (249/512) (1991/65536) (by norm_num) hx10
  have hc10r : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8982541953/10000000000) := cos_encl2 _ (249/512) (isub (8694478033/10000000000) (8982541953/10000000000) (imul_nn (70691761/80000000) (8840549861/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-35498023/2500000000) (35498023/2500000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (617800897/1250000000) := sin_encl2 _ (249/512) (iadd (4403094083/10000000000) (617800897/1250000000) (imul_nn (467167219/1000000000) (4673829069/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-268578107/10000000000) (268578107/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8982541953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (617800897/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1722336977/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (46114723/250000000) := imul_nn (1722336977/10000000000) (46114723/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1395573/16000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1014936481/10000000000) := imul_nn (1395573/16000000) (1014936481/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (344891553/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3898730417/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (175913171/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (328861773/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (8496941899157707379/256000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (116313/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (925/512) (2087/65536) (by norm_num) hx11
  have hc11r : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25322747/125000000) := cos_encl2 _ (925/512) (isub (-1323137663/5000000000) (-25322747/125000000) (imul_py (-1168319973/5000000000) (-116772757/500000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-15481769/500000000) (15481769/500000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391903383/400000000) := sin_encl2 _ (925/512) (iadd (4821916679/5000000000) (391903383/400000000) (imul_nn (4859121937/5000000000) (9723174059/10000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-18602629/2500000000) (18602629/2500000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-25322747/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (391903383/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-127238313/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-46911713/1250000000) := imul_px (-127238313/2500000000) (-46911713/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1786570561/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (942175683/5000000000) := imul_nn (1786570561/10000000000) (942175683/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (562544793/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3523436713/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2138396903/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3528660231/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (17610533427040915481/512000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (390495/131072) (399137/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6169/2048) (4321/131072) (by norm_num) hx12
  have hc12r : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9868489791/10000000000) := cos_encl2 _ (6169/2048) (isub (-4979474329/5000000000) (-9868489791/10000000000) (imul_py (-9916413509/10000000000) (-495551247/500000000) pt98.1 hd12.1 (by norm_num)) (imul_px (-42535149/10000000000) (42535149/10000000000) pt98.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1617159823/10000000000) := sin_encl2 _ (6169/2048) (iadd (60164847/625000000) (1617159823/10000000000) (imul_nn (1289548127/10000000000) (40320289/312500000) pt98.2 hd12.1 (by norm_num)) (imul_nx (-13076423/400000000) (13076423/400000000) pt98.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9868489791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1617159823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1804167027/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-171969323/1000000000) := imul_px (-1804167027/10000000000) (-171969323/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (83875107/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (58593061/2000000000) := imul_nn (83875107/5000000000) (58593061/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (89202429/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1803743483/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2306147117/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (59712899/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (18177796096323265113/512000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (544681/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8441/2048) (4457/131072) (by norm_num) hx13
  have hc13r : (-1463178939/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-660586397/1250000000) := cos_encl2 _ (8441/2048) (isub (-1463178939/2500000000) (-660586397/1250000000) (imul_py (-2785156843/5000000000) (-2783546623/5000000000) pt99.1 hd13.1 (by norm_num)) (imul_nx (-28240207/1000000000) (28240207/1000000000) pt99.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8494328661/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-405534949/500000000) := sin_encl2 _ (8441/2048) (iadd (-8494328661/10000000000) (-405534949/500000000) (imul_py (-1038114317/1250000000) (-1660022621/2000000000) pt99.2 hd13.1 (by norm_num)) (imul_nx (-1515313/80000000) (1515313/80000000) pt99.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1463178939/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-660586397/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8494328661/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-405534949/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-501754987/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-217629487/2500000000) := imul_px (-501754987/5000000000) (-217629487/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-58257697/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-167003823/1250000000) := imul_px (-58257697/400000000) (-167003823/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-557497829/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (186645107/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (212426173/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (310699369/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (233787491187208573/6400000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670163/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10543/2048) (4589/131072) (by norm_num) hx14
  have hc14r : (194958693/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536608193/10000000000) := cos_encl2 _ (10543/2048) (isub (194958693/500000000) (4536608193/10000000000) (imul_nn (4216598067/10000000000) (2109591993/5000000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-317424207/10000000000) (317424207/10000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9214057179/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89130623/100000000) := sin_encl2 _ (10543/2048) (iadd (-9214057179/10000000000) (-89130623/100000000) (imul_py (-4533169049/5000000000) (-9060781381/10000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-147719081/10000000000) (147719081/10000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (194958693/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4536608193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9214057179/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-89130623/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (152419607/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (739211279/10000000000) := imul_nn (152419607/2500000000) (739211279/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1501371663/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1393654659/10000000000) := imul_px (-1501371663/10000000000) (-1393654659/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (52180599/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (836218407/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-651666971/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1091940293/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-104527301/2000000000) (-3098223/2000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-2259356117/2500000000) (1514320713/1000000000) hT hI14 (by norm_num)
  have e3 := icmul (1066937249/1250000000) (5174478953/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-1024562981/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (25476673921/10000000000) := iadd (-1024562981/10000000000) (25476673921/10000000000) (iadd (-9560060973/10000000000) (3025543203/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (180568313/2500000000) (23193628121/10000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-170615671/5000000000) (203645929/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-10509601641/5000000000) (-9755582613/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (20029792549/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8910812549/2000000000) := isub (20029792549/10000000000) (8910812549/2000000000) (isub (518627323/10000000000) (23534859463/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-9240141/400000000) (-180998283/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-10410634271/5000000000) (-19290684703/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-21052272067/10000000000) (-9735841493/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8439044959/10000000000) (2050300659/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (206870613/5000000000) (93835729/2000000000) hM hi14 (by norm_num)
  have hYI := isub (3984933157/5000000000) (9837762069/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192545701027/1000000000) (-14984331429/78125000) hm hsq (by norm_num)
  have hwi := imul_nn (51906738281/10000000000) (7042427063/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-142331953923/10000000000) (-116935982467/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1691728069/2000000000) (-7234006763/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-37697648567/2500000000) (-12416998923/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3164641859/10000000000) (2082336607/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (133651093171/5000000000) (57816531871/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-35739752187/1250000000) (-32892189141/1250000000) g3 g4 (by norm_num)
  have hPR2 : (156274309/200000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (35263702877/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1676127319/1250000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (39002834867/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (156274309/200000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1676127319/1250000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (11/16) (45/64) (14201/1024) (683435/4194304) (156274309/200000000) (1676127319/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (2456167034310866109/256000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3471971/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (425/128) (9629/1048576) (by norm_num) hx2
  have hc2r : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38374927/39062500) := cos_encl2 _ (425/128) (isub (-9857045211/10000000000) (-38374927/39062500) (imul_py (-123009009/125000000) (-9840305803/10000000000) pt88.1 hd2.1 (by norm_num)) (imul_nx (-16324491/10000000000) (16324491/10000000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-421814489/2500000000) := sin_encl2 _ (425/128) (iadd (-1868066211/10000000000) (-421814489/2500000000) (imul_py (-1777699561/10000000000) (-888812303/5000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-1807333/200000000) (1807333/200000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-38374927/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-421814489/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-378412217/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-37308013/62500000) := imul_px (-378412217/625000000) (-37308013/62500000) hp2 hc2 (by norm_num)
  have hi2 : (-143430219/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-512608807/5000000000) := imul_px (-143430219/1250000000) (-512608807/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (246587783/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (25191987/62500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-143430219/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-512608807/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (3892932644892145243/256000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2768453/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5437/2048) (15291/1048576) (by norm_num) hx3
  have hc3r : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8769150061/10000000000) := cos_encl2 _ (5437/2048) (isub (-1113315859/1250000000) (-8769150061/10000000000) (imul_py (-8838308341/10000000000) (-552335537/625000000) pt89.1 hd3.1 (by norm_num)) (imul_px (-68218531/10000000000) (68218531/10000000000) pt89.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4806952263/10000000000) := sin_encl2 _ (5437/2048) (iadd (4548683227/10000000000) (4806952263/10000000000) (imul_nn (4677569043/10000000000) (4678066447/10000000000) pt89.2 hd3.1 (by norm_num)) (imul_nx (-16110727/1250000000) (16110727/1250000000) pt89.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8769150061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4806952263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4113700167/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3981314311/10000000000) := imul_px (-4113700167/10000000000) (-3981314311/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (82606581/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1110105017/5000000000) := imul_nn (82606581/400000000) (1110105017/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-168295639/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (49403609/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (917722773/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (59749621/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (4912334068625027673/256000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355507/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (183/512) (19277/1048576) (by norm_num) hx4
  have hc4r : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (589521089/625000000) := cos_encl2 _ (183/512) (isub (581382369/625000000) (589521089/625000000) (imul_nn (4683218067/5000000000) (4684009597/5000000000) pt90.1 hd4.1 (by norm_num)) (imul_px (-6431823/1000000000) (6431823/1000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670823539/10000000000) := sin_encl2 _ (183/512) (iadd (3325789373/10000000000) (3670823539/10000000000) (imul_nn (3498010849/10000000000) (3498602063/10000000000) pt90.2 hd4.1 (by norm_num)) (imul_px (-43055369/2500000000) (43055369/2500000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (589521089/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3670823539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1717200587/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (889684623/2500000000) := imul_nn (1717200587/5000000000) (889684623/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (613951309/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1384969647/10000000000) := imul_nn (613951309/5000000000) (1384969647/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (653221107/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3608142101/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2145625391/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2579962067/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (11406086485413854529/512000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1797235/524288) (1819533/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (883/256) (11149/524288) (by norm_num) hx5
  have hc5r : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946400591/1000000000) := cos_encl2 _ (883/256) (isub (-1199367567/1250000000) (-946400591/1000000000) (imul_py (-74457427/78125000) (-952839579/1000000000) pt91.1 hd5.1 (by norm_num)) (imul_nx (-1609747/250000000) (1609747/250000000) pt91.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824618237/10000000000) := sin_encl2 _ (883/256) (iadd (-646127551/2000000000) (-2824618237/10000000000) (imul_py (-302797031/1000000000) (-1513642841/5000000000) pt91.2 hd5.1 (by norm_num)) (imul_nx (-40533489/2000000000) (40533489/2000000000) pt91.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-946400591/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2824618237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3094419703/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-148819591/500000000) := imul_px (-3094419703/10000000000) (-148819591/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-130237247/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-444165541/5000000000) := imul_px (-130237247/1250000000) (-444165541/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (21460729/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (631750281/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (220745483/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (338326197/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (12698199358412606527/512000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (780053/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12237/2048) (3115/131072) (by norm_num) hx6
  have hc6r : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (384048721/400000000) := cos_encl2 _ (12237/2048) (isub (9454395067/10000000000) (384048721/400000000) (imul_nn (297701907/312500000) (2382288017/2500000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-72065957/10000000000) (72065957/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-701261709/2500000000) := sin_encl2 _ (12237/2048) (iadd (-325883453/1000000000) (-701261709/2500000000) (imul_py (-379046107/1250000000) (-303151251/1000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-113232837/5000000000) (113232837/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (384048721/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-701261709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2608178569/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1361943027/5000000000) := imul_nn (2608178569/10000000000) (1361943027/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-184907663/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-773826669/10000000000) := imul_px (-184907663/2000000000) (-773826669/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2779864401/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (671127267/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1791891/100000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (229451079/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (13790665226348383973/512000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (472333/262144) (485875/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3743/2048) (6771/262144) (by norm_num) hx7
  have hc7r : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2289590757/10000000000) := cos_encl2 _ (3743/2048) (isub (-1395039537/5000000000) (-2289590757/10000000000) (imul_py (-1270129301/5000000000) (-2539411229/10000000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-31227559/1250000000) (31227559/1250000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737587409/10000000000) := sin_encl2 _ (3743/2048) (iadd (480156739/500000000) (9737587409/10000000000) (imul_nn (9668747921/10000000000) (2417993567/2500000000) pt93.2 hd7.1 (by norm_num)) (imul_nx (-65613141/10000000000) (65613141/10000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2289590757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9737587409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44390209/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-565383801/10000000000) := imul_px (-44390209/625000000) (-565383801/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2371365637/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (619700773/2500000000) := imul_nn (2371365637/10000000000) (619700773/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2069621057/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1395126267/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2550554737/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (212287963/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (14737002205878371387/512000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913739/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/512) (14453/524288) (by norm_num) hx8
  have hc8r : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452775109/10000000000) := cos_encl2 _ (1883/512) (isub (-873767781/1000000000) (-8452775109/10000000000) (imul_py (-8596859723/10000000000) (-2148398299/2500000000) pt94.1 hd8.1 (by norm_num)) (imul_nx (-140818087/10000000000) (140818087/10000000000) pt94.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869299123/10000000000) := sin_encl2 _ (1883/512) (iadd (-2672608899/5000000000) (-4869299123/10000000000) (imul_py (-5108228941/10000000000) (-255314399/500000000) pt94.2 hd8.1 (by norm_num)) (imul_nx (-236988857/10000000000) (236988857/10000000000) pt94.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452775109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869299123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-101246779/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1896282651/10000000000) := imul_px (-101246779/500000000) (-1896282651/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-154842653/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-273092781/2500000000) := imul_px (-154842653/1250000000) (-273092781/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (44685477/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (893969883/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1311813513/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (576059071/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (3892932644893789427/128000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2768453/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5437/1024) (15291/524288) (by norm_num) hx9
  have hc9r : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5864313429/10000000000) := cos_encl2 _ (5437/1024) (isub (2689786371/5000000000) (5864313429/10000000000) (imul_nn (2810373653/5000000000) (1124627773/2000000000) pt95.1 hd9.1 (by norm_num)) (imul_nx (-60293641/2500000000) (60293641/2500000000) pt95.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324068857/400000000) := sin_encl2 _ (5437/1024) (iadd (-8433239091/10000000000) (-324068857/400000000) (imul_py (-8269238739/10000000000) (-8265721777/10000000000) pt95.2 hd9.1 (by norm_num)) (imul_px (-5125011/312500000) (5125011/312500000) pt95.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5864313429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-324068857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1108882821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (156378047/1250000000) := imul_nn (1108882821/10000000000) (156378047/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-899524539/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-104374689/625000000) := imul_px (-899524539/5000000000) (-104374689/625000000) hp9 hs9 (by norm_num)
  have hS9 : (576784149/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2144994259/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-97447113/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31712063/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (1631842055404217057/51200000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (29881/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (249/512) (1991/65536) (by norm_num) hx10
  have hc10r : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8982541953/10000000000) := cos_encl2 _ (249/512) (isub (8694478033/10000000000) (8982541953/10000000000) (imul_nn (70691761/80000000) (8840549861/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-35498023/2500000000) (35498023/2500000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (617800897/1250000000) := sin_encl2 _ (249/512) (iadd (4403094083/10000000000) (617800897/1250000000) (imul_nn (467167219/1000000000) (4673829069/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-268578107/10000000000) (268578107/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8982541953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (617800897/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (830736393/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1779403821/10000000000) := imul_nn (830736393/5000000000) (1779403821/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (841410027/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (979070097/10000000000) := imul_nn (841410027/10000000000) (979070097/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (703760271/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (766484/1953125) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (177087231/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1613311357/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (8496941899157707379/256000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (116313/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (925/512) (2087/65536) (by norm_num) hx11
  have hc11r : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25322747/125000000) := cos_encl2 _ (925/512) (isub (-1323137663/5000000000) (-25322747/125000000) (imul_py (-1168319973/5000000000) (-116772757/500000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-15481769/500000000) (15481769/500000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391903383/400000000) := sin_encl2 _ (925/512) (iadd (4821916679/5000000000) (391903383/400000000) (imul_nn (4859121937/5000000000) (9723174059/10000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-18602629/2500000000) (18602629/2500000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-25322747/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (391903383/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-122559283/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-18074633/500000000) := imul_px (-122559283/2500000000) (-18074633/500000000) hp11 hc11 (by norm_num)
  have hi11 : (107554453/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1815056699/10000000000) := imul_nn (107554453/625000000) (1815056699/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (145300247/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (178145271/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (207504571/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (428546007/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp105 rp106 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (17610533427040915481/512000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (390495/131072) (399137/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6169/2048) (4321/131072) (by norm_num) hx12
  have hc12r : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9868489791/10000000000) := cos_encl2 _ (6169/2048) (isub (-4979474329/5000000000) (-9868489791/10000000000) (imul_py (-9916413509/10000000000) (-495551247/500000000) pt98.1 hd12.1 (by norm_num)) (imul_px (-42535149/10000000000) (42535149/10000000000) pt98.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1617159823/10000000000) := sin_encl2 _ (6169/2048) (iadd (60164847/625000000) (1617159823/10000000000) (imul_nn (1289548127/10000000000) (40320289/312500000) pt98.2 hd12.1 (by norm_num)) (imul_nx (-13076423/400000000) (13076423/400000000) pt98.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9868489791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1617159823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-347091931/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-827101379/5000000000) := imul_px (-347091931/2000000000) (-827101379/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (80680921/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (11272337/400000000) := imul_nn (80680921/5000000000) (11272337/400000000) hp12 hs12 (by norm_num)
  have hS12 : (589344297/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (954351331/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (8735967/39062500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3710176481/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-566646103/10000000000) (-165753083/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (3869487383/1250000000) (2572666807/500000000) hT hI12 (by norm_num)
  have e3 := icmul (-1041275793/500000000) (-2481304137/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (9563737101/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (31437149961/10000000000) := iadd (9563737101/10000000000) (31437149961/10000000000) (iadd (30389252961/10000000000) (51287583057/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (509849003/625000000) (413596901/156250000) hT hS12 (by norm_num)
  have f2 := imul_py (-1101458643/10000000000) (-78623703/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (242042763/1250000000) (33817011/100000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1351218143/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (25635318203/10000000000) := isub (1351218143/2500000000) (25635318203/10000000000) (isub (1098321709/1250000000) (27571660307/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (18609781/400000000) (257607293/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (27919223/125000000) (3908165473/10000000000) hT hi12 (by norm_num)
  have hY := iadd (539756473/2000000000) (4423380059/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1203381961/500000000) (-11448569283/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-83661877/10000000000) (-22691509/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-12011128101/5000000000) (-22813476689/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-481348383427/2500000000) (-1917930946349/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14058074951/2500000000) (30336608887/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (31726466611/1000000000) (13365771191/400000000) hw hr12 (by norm_num)
  have g2 := imul_nn (907374747/10000000000) (341964479/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (318172040857/10000000000) (33585410217/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10529592159/10000000000) (-4650981271/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-13564802981/2500000000) (-30948087033/10000000000) hw hi12 (by norm_num)
  have hZI := isub (10209247437/5000000000) (22478624691/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2390393783/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (32420078933/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16953406019/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (1518345977/400000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2390393783/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16953406019/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (45/64) (23/32) (14201/1024) (730905/4194304) (2390393783/2500000000) (16953406019/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (45/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-19/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10305239/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (4921691555559278907/512000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1745613/524288) (1755443/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3419/1024) (4915/524288) (by norm_num) hx2
  have hc2r : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893619563/5000000000) := cos_encl2 _ (3419/1024) (isub (-2456104513/2500000000) (-4893619563/5000000000) (imul_py (-9806044037/10000000000) (-9805613141/10000000000) pt107.1 hd2.1 (by norm_num)) (imul_nx (-3674803/2000000000) (3674803/2000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-466990133/2500000000) := sin_encl2 _ (3419/1024) (iadd (-256487813/1250000000) (-466990133/2500000000) (imul_py (-1959974581/10000000000) (-391977691/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-91927923/10000000000) (91927923/10000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4893619563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-466990133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-610026669/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1502928709/2500000000) := imul_px (-610026669/1000000000) (-1502928709/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-637042949/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-573688141/5000000000) := imul_px (-637042949/5000000000) (-573688141/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (389973331/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (997071291/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-637042949/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-573688141/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (968621/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (7800696555681297389/512000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1414949/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5497/2048) (7717/524288) (by norm_num) hx3
  have hc3r : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4452780333/5000000000) := cos_encl2 _ (5497/2048) (isub (-9036564983/10000000000) (-4452780333/5000000000) (imul_py (-1794309749/2000000000) (-1121322113/1250000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-32508119/5000000000) (32508119/5000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274606759/5000000000) := sin_encl2 _ (5497/2048) (iadd (4284630407/10000000000) (2274606759/5000000000) (imul_nn (2208341359/5000000000) (4417161207/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-132052311/10000000000) (132052311/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4452780333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274606759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-84920523/200000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2056625623/5000000000) := imul_px (-84920523/200000000) (-2056625623/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (989480731/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2137546689/10000000000) := imul_nn (989480731/5000000000) (2137546689/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-8657321/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-62483041/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (176218891/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (990170407/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1582473/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (9843383111125161279/512000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196989/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (807/2048) (9603/524288) (by norm_num) hx4
  have hc4r : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2325991207/2500000000) := cos_encl2 _ (807/2048) (isub (1832354919/2000000000) (2325991207/2500000000) (imul_nn (1154011909/1250000000) (9233644151/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-70320677/10000000000) (70320677/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (62630823/156250000) := sin_encl2 _ (807/2048) (iadd (917369211/2500000000) (62630823/156250000) (imul_nn (1919301377/5000000000) (1919623381/5000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-16912591/1000000000) (16912591/1000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2325991207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (62630823/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (345665477/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (717434093/2000000000) := imul_nn (345665477/1000000000) (717434093/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (173057557/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1545439641/10000000000) := imul_nn (173057557/1250000000) (1545439641/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (311036193/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3462204383/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (104466801/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (39618907/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5410737/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454871/131072) (460457/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7151/2048) (2793/131072) (by norm_num) hx5
  have hc5r : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318139969/10000000000) := cos_encl2 _ (7151/2048) (isub (-1183306343/1250000000) (-9318139969/10000000000) (imul_py (-4696680833/5000000000) (-9391229047/10000000000) pt110.1 hd5.1 (by norm_num)) (imul_nx (-36544539/5000000000) (36544539/5000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161451909/500000000) := sin_encl2 _ (7151/2048) (iadd (-726028259/2000000000) (-161451909/500000000) (imul_py (-34299791/100000000) (-27433603/80000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-40032439/2000000000) (40032439/2000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318139969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-161451909/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1565364713/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-150257363/500000000) := imul_px (-1565364713/5000000000) (-150257363/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-600277257/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1041381141/10000000000) := imul_px (-600277257/5000000000) (-1041381141/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-2545937/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (457057123/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (444390753/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1494228907/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4759727/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3145107/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6167/1024) (12397/524288) (by norm_num) hx6
  have hc6r : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430747067/2500000000) := cos_encl2 _ (6167/1024) (isub (9598380751/10000000000) (2430747067/2500000000) (imul_nn (4829666993/5000000000) (9662035033/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-12190647/2000000000) (12190647/2000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174310877/5000000000) := sin_encl2 _ (6167/1024) (iadd (-2806267773/10000000000) (-1174310877/5000000000) (imul_py (-64445127/250000000) (-2577084447/10000000000) pt111.2 hd6.1 (by norm_num)) (imul_px (-228462693/10000000000) (228462693/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2430747067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174310877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2723078251/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (354593721/1250000000) := imul_nn (2723078251/10000000000) (354593721/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-102343529/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-333154153/5000000000) := imul_px (-102343529/1250000000) (-333154153/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (540542151/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3293806891/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (35016637/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (827920601/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (533851/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (485763/262144) (499325/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (481/256) (6781/262144) (by norm_num) hx7
  have hc7r : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785073267/10000000000) := cos_encl2 _ (481/256) (isub (-131162973/400000000) (-2785073267/10000000000) (imul_py (-3032581091/10000000000) (-3031566501/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-123246617/5000000000) (123246617/5000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921505941/2000000000) := sin_encl2 _ (481/256) (iadd (1180931409/1250000000) (1921505941/2000000000) (imul_nn (9525896449/10000000000) (595567783/625000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-78445177/10000000000) (78445177/10000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785073267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921505941/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-860491553/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-708968233/10000000000) := imul_px (-860491553/10000000000) (-708968233/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (75154473/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (252119877/1000000000) := imul_nn (75154473/312500000) (252119877/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (921109601/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1292419329/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (247497641/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3349119371/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1944037/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (123225/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7645/2048) (905/32768) (by norm_num) hx8
  have hc8r : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1628988583/2000000000) := cos_encl2 _ (7645/2048) (isub (-4228014897/5000000000) (-1628988583/2000000000) (imul_py (-8302069511/10000000000) (-4149451599/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-153960283/10000000000) (153960283/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-667892131/1250000000) := sin_encl2 _ (7645/2048) (iadd (-90685047/156250000) (-667892131/1250000000) (imul_py (-5574553063/10000000000) (-5572426993/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-45857989/2000000000) (45857989/2000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1628988583/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-667892131/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-506095461/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1887568281/10000000000) := imul_px (-506095461/2500000000) (-1887568281/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1389445721/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-619128711/5000000000) := imul_px (-1389445721/10000000000) (-619128711/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-91081321/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (697270377/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1085530689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2110861949/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3579051/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (7800696555684592021/256000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5598013/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10993/2048) (30403/1048576) (by norm_num) hx9
  have hc9r : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6323756747/10000000000) := cos_encl2 _ (10993/2048) (isub (2930707523/5000000000) (6323756747/10000000000) (imul_nn (6091305141/10000000000) (1523466663/2500000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-45978019/2000000000) (45978019/2000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874355057/5000000000) := sin_encl2 _ (10993/2048) (iadd (-1621084173/2000000000) (-3874355057/5000000000) (imul_py (-7928731881/10000000000) (-3962699549/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-22086123/1250000000) (22086123/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6323756747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3874355057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1250404321/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1396155341/10000000000) := imul_nn (1250404321/10000000000) (1396155341/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1789510109/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1653017323/10000000000) := imul_px (-1789510109/10000000000) (-1653017323/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1068241679/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1046712859/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-35198971/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (228922313/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3323491/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (3269901090559515511/102400000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (270705/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (35/64) (16015/524288) (by norm_num) hx10
  have hc10r : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4350191999/5000000000) := cos_encl2 _ (35/64) (isub (4189353081/5000000000) (4350191999/5000000000) (imul_nn (8537552617/10000000000) (8541537543/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-31769291/2000000000) (31769291/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092223367/2000000000) := sin_encl2 _ (35/64) (iadd (4936867927/10000000000) (1092223367/2000000000) (imul_nn (2598889671/5000000000) (260010271/500000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-52182283/2000000000) (52182283/2000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4350191999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1092223367/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (165978399/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (223330879/1250000000) := imul_nn (165978399/1000000000) (223330879/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (488985661/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1121454891/10000000000) := imul_nn (488985661/5000000000) (1121454891/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2728025669/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (15520291/40000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (136995951/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1579299517/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3108067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (17026255384498180117/512000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (498535/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1915/1024) (8295/262144) (by norm_num) hx11
  have hc11r : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-528975469/2000000000) := cos_encl2 _ (1915/1024) (isub (-3251073061/10000000000) (-528975469/2000000000) (imul_py (-2948713321/10000000000) (-589447417/2000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-15117987/500000000) (15117987/500000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412168891/2500000000) := sin_encl2 _ (1915/1024) (iadd (9457280027/10000000000) (2412168891/2500000000) (imul_nn (9550585909/10000000000) (4777684841/5000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-46652941/5000000000) (46652941/5000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-528975469/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2412168891/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-156318221/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-489977359/10000000000) := imul_px (-156318221/2500000000) (-489977359/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1752010581/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (185571197/1000000000) := imul_nn (1752010581/10000000000) (185571197/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (420550557/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3390095391/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2026002483/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3435011487/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2923615/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (798271/262144) (815553/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (197/64) (8641/262144) (by norm_num) hx12
  have hc12r : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4976768789/5000000000) := cos_encl2 _ (197/64) (isub (-5000386359/5000000000) (-4976768789/5000000000) (imul_py (-1995973209/2000000000) (-9974444251/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-20906673/10000000000) (20906673/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1881279/19531250) := sin_encl2 _ (197/64) (iadd (60988327/2000000000) (1881279/19531250) (imul_nn (126781191/2000000000) (19820329/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-2056027/62500000) (2056027/62500000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4976768789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1881279/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-181174389/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-346902749/2000000000) := imul_px (-181174389/1000000000) (-346902749/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (13284861/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (87248189/5000000000) := imul_nn (13284861/2500000000) (87248189/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (58201779/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (827790823/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2079141927/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (721901573/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1381809/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp100 rp101 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4356917/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8579/2048) (35531/1048576) (by norm_num) hx13
  have hc13r : (-5291969817/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2351067789/5000000000) := cos_encl2 _ (8579/2048) (isub (-5291969817/10000000000) (-2351067789/5000000000) (imul_py (-2499243753/5000000000) (-4995617889/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-293482311/10000000000) (293482311/10000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8830500861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697356203/2000000000) := sin_encl2 _ (8579/2048) (iadd (-8830500861/10000000000) (-1697356203/2000000000) (imul_py (-8661127101/10000000000) (-346246191/400000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-529293/31250000) (529293/31250000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5291969817/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2351067789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8830500861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697356203/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-226841039/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-774556787/10000000000) := imul_px (-226841039/2500000000) (-774556787/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-757041351/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1397980497/10000000000) := imul_px (-757041351/5000000000) (-1397980497/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-616355261/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (881024859/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (22602369/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (276440921/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2623301/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (683435/4194304) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (468465664223161979/12800000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1376937/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (5343/1024) (9129/262144) (by norm_num) hx14
  have hc14r : (283362113/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5146147929/10000000000) := cos_encl2 _ (5343/1024) (isub (283362113/625000000) (5146147929/10000000000) (imul_nn (241925151/500000000) (4841438717/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_nx (-76177303/2500000000) (76177303/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4459242063/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575978351/10000000000) := sin_encl2 _ (5343/1024) (iadd (-4459242063/5000000000) (-8575978351/10000000000) (imul_py (-4374942033/5000000000) (-8744578411/10000000000) pt119.2 hd14.1 (by norm_num)) (imul_px (-8430003/500000000) (8430003/500000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (283362113/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5146147929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4459242063/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8575978351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (70890819/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (419265939/5000000000) := imul_nn (70890819/1000000000) (419265939/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-58128397/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1340947901/10000000000) := imul_px (-58128397/400000000) (-1340947901/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (92552929/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1719556737/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8881507/100000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (870579467/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2499081/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2607099/16777216) := rpow_mid 15 (by norm_num) rp121 rp122 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3218823/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12647/2048) (18809/524288) (by norm_num) hx15
  have hc15r : (989682321/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4990242163/5000000000) := cos_encl2 _ (12647/2048) (isub (989682321/1000000000) (4990242163/5000000000) (imul_nn (62096593/62500000) (621365791/625000000) pt120.1 hd15.1 (by norm_num)) (imul_nx (-3863167/1000000000) (3863167/1000000000) pt120.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-286699701/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-359735621/5000000000) := sin_encl2 _ (12647/2048) (iadd (-286699701/2000000000) (-359735621/5000000000) (imul_py (-215366271/2000000000) (-134517299/1250000000) pt120.2 hd15.1 (by norm_num)) (imul_px (-7133343/200000000) (7133343/200000000) pt120.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (989682321/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4990242163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-286699701/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-359735621/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (184274933/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (48466233/312500000) := imul_nn (184274933/1250000000) (48466233/312500000) hp15 hc15 (by norm_num)
  have hi15 : (-222758801/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-107170159/10000000000) := imul_px (-222758801/10000000000) (-107170159/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1566752393/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3270476193/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1110909501/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (190852327/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1194105/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2493951/16777216) := rpow_mid 16 (by norm_num) rp124 rp125 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (19686766222256897621/512000000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (787957/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (807/1024) (38411/1048576) (by norm_num) hx16
  have hc16r : (424224107/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (365587827/500000000) := cos_encl2 _ (807/1024) (isub (424224107/625000000) (365587827/500000000) (imul_nn (7047305391/10000000000) (7052036861/10000000000) pt123.1 hd16.1 (by norm_num)) (imul_px (-259719679/10000000000) (259719679/10000000000) pt123.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3413481713/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7348374963/10000000000) := sin_encl2 _ (807/1024) (iadd (3413481713/5000000000) (7348374963/10000000000) (imul_nn (1771322677/2500000000) (7090047681/10000000000) pt123.2 hd16.1 (by norm_num)) (imul_px (-129163641/5000000000) (129163641/5000000000) pt123.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (424224107/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (365587827/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3413481713/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7348374963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (38648081/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (543450193/5000000000) := imul_nn (38648081/400000000) (543450193/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (971807379/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1092343753/10000000000) := imul_nn (971807379/10000000000) (1092343753/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1266477209/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4357376579/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-69551061/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1855753061/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (572137/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2392141/16777216) := rpow_mid 17 (by norm_num) rp127 rp128 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (10058615674732243619/256000000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1669701/1048576) (1748411/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1669/1024) (39355/1048576) (by norm_num) hx17
  have hc17r : (-30162021/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43088327/2000000000) := cos_encl2 _ (1669/1024) (isub (-30162021/312500000) (-43088327/2000000000) (imul_py (-73815139/1250000000) (-118021039/2000000000) pt126.1 hd17.1 (by norm_num)) (imul_px (-9366589/250000000) (9366589/250000000) pt126.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9953354753/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004712367/10000000000) := sin_encl2 _ (1669/1024) (iadd (9953354753/10000000000) (10004712367/10000000000) (imul_nn (1995103621/2000000000) (1996509803/2000000000) pt126.2 hd17.1 (by norm_num)) (imul_nx (-2770419/1250000000) (2770419/1250000000) pt126.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-30162021/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-43088327/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9953354753/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10004712367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-137618651/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-14693991/5000000000) := imul_px (-137618651/10000000000) (-14693991/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (339429529/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (178312381/1250000000) := imul_nn (339429529/2500000000) (178312381/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2395335767/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4327988597/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (609307997/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3282252109/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (549599/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2299961/16777216) := rpow_mid 18 (by norm_num) rp130 rp131 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (5130771166733759503/128000000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2500889/1048576) (2581223/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4963/2048) (40167/1048576) (by norm_num) hx18
  have hc18r : (-778164841/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271960297/10000000000) := cos_encl2 _ (4963/2048) (isub (-778164841/1000000000) (-7271960297/10000000000) (imul_py (-1505913303/2000000000) (-470252637/625000000) pt129.1 hd18.1 (by norm_num)) (imul_px (-50416379/2000000000) (50416379/2000000000) pt129.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6287443677/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6869130541/10000000000) := sin_encl2 _ (4963/2048) (iadd (6287443677/10000000000) (6869130541/10000000000) (imul_nn (6575873031/10000000000) (6580701187/10000000000) pt129.2 hd18.1 (by norm_num)) (imul_nx (-144214677/5000000000) (144214677/5000000000) pt129.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-778164841/1000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271960297/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6287443677/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6869130541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1066773407/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1905757/20000000) := imul_px (-1066773407/10000000000) (-1905757/20000000) hp18 hc18 (by norm_num)
  have hi18 : (411936373/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (94167783/1000000000) := imul_nn (411936373/5000000000) (94167783/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (33214059/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3375110097/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (102124437/500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4223929939/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1058195/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1108019/8388608) := rpow_mid 19 (by norm_num) rp133 rp134 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3287125/1048576) (3368875/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (1625/512) (40875/1048576) (by norm_num) hx19
  have hc19r : (-10007368497/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-997464733/1000000000) := cos_encl2 _ (1625/512) (isub (-10007368497/10000000000) (-997464733/1000000000) (imul_py (-4997402411/5000000000) (-1997442201/2000000000) pt132.1 hd19.1 (by norm_num)) (imul_nx (-502547/400000000) (502547/400000000) pt132.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-22247211/312500000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67557849/10000000000) := sin_encl2 _ (1625/512) (iadd (-22247211/312500000) (67557849/10000000000) (imul_py (-32229889/1000000000) (-322054013/10000000000) pt132.2 hd19.1 (by norm_num)) (imul_nx (-194805931/5000000000) (194805931/5000000000) pt132.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-10007368497/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-997464733/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-22247211/312500000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67557849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-264366971/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-629134293/5000000000) := imul_px (-264366971/2000000000) (-629134293/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-23508389/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (8923457/10000000000) := imul_px (-23508389/2500000000) (8923457/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (1345501/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (2116841511/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (121778449/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1058213349/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_py (-661512973/10000000000) (-499307/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (168884351/62500000) (14703378447/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-5022972449/2000000000) (-11953551567/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (622560471/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17452206713/5000000000) := iadd (622560471/5000000000) (17452206713/5000000000) (iadd (26359983187/10000000000) (735143957/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (93298143/10000000000) (14706260263/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1322766687/10000000000) (-36152977/625000000) hM hI19 (by norm_num)
  have f3 := icmul (-446659391/2500000000) (169545683/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (125550023/2500000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (32521924777/10000000000) := isub (125550023/2500000000) (32521924777/10000000000) (isub (26869831/400000000) (30735287213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (45/64) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (186774243/5000000000) (413073393/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1306552183/10000000000) (123987253/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-933003697/10000000000) (268530323/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18366275701/10000000000) (-3489975037/2000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-2788581/10000000000) (29385487/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-4598915297/2500000000) (-4361771651/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-225/1024) (-209/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-966388626099/5000000000) (-1925300760269/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (26002807617/5000000000) (14111633301/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (60563636631/2500000000) (255481233891/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-21231473/400000000) (25184911/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (241723759699/10000000000) (255531603713/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-466331219/625000000) (-3271851597/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-1724705471/10000000000) (18174591799/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-25635891303/10000000000) (-4818997723/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2036782547/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (36491667923/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4556652637/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (41698619417/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2036782547/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4556652637/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (11/16) (45/64) (3557/256) (1108019/8388608) (2036782547/10000000000) (4556652637/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (45/64) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-19/64) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2576311/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (4921691555559278907/512000000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1745613/524288) (1755443/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3419/1024) (4915/524288) (by norm_num) hx2
  have hc2r : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893619563/5000000000) := cos_encl2 _ (3419/1024) (isub (-2456104513/2500000000) (-4893619563/5000000000) (imul_py (-9806044037/10000000000) (-9805613141/10000000000) pt107.1 hd2.1 (by norm_num)) (imul_nx (-3674803/2000000000) (3674803/2000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-466990133/2500000000) := sin_encl2 _ (3419/1024) (iadd (-256487813/1250000000) (-466990133/2500000000) (imul_py (-1959974581/10000000000) (-391977691/2000000000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-91927923/10000000000) (91927923/10000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2456104513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4893619563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256487813/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-466990133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6034554553/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-743369583/1250000000) := imul_px (-6034554553/10000000000) (-743369583/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-157545179/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1135016749/10000000000) := imul_px (-157545179/1250000000) (-1135016749/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3965445447/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (506630417/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-157545179/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1135016749/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7748973/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (7800696555681297389/512000000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399515/524288) (1414949/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5497/2048) (7717/524288) (by norm_num) hx3
  have hc3r : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4452780333/5000000000) := cos_encl2 _ (5497/2048) (isub (-9036564983/10000000000) (-4452780333/5000000000) (imul_py (-1794309749/2000000000) (-1121322113/1250000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-32508119/5000000000) (32508119/5000000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2274606759/5000000000) := sin_encl2 _ (5497/2048) (iadd (4284630407/10000000000) (2274606759/5000000000) (imul_nn (2208341359/5000000000) (4417161207/10000000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-132052311/10000000000) (132052311/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9036564983/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4452780333/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4284630407/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2274606759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4173761491/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-808649319/2000000000) := imul_px (-4173761491/10000000000) (-808649319/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (972640463/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2101167007/10000000000) := imul_nn (972640463/5000000000) (2101167007/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-52079011/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9796741/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (342459747/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (483075129/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6329897/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (9843383111125161279/512000000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196989/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (807/2048) (9603/524288) (by norm_num) hx4
  have hc4r : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2325991207/2500000000) := cos_encl2 _ (807/2048) (isub (1832354919/2000000000) (2325991207/2500000000) (imul_nn (1154011909/1250000000) (9233644151/10000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-70320677/10000000000) (70320677/10000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (62630823/156250000) := sin_encl2 _ (807/2048) (iadd (917369211/2500000000) (62630823/156250000) (imul_nn (1919301377/5000000000) (1919623381/5000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-16912591/1000000000) (16912591/1000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1832354919/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2325991207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (917369211/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (62630823/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3382585531/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3510304633/10000000000) := imul_nn (3382585531/10000000000) (3510304633/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1354794221/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (302464797/2000000000) := imul_nn (1354794221/10000000000) (302464797/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3174269487/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1760050687/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (407942743/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2478474243/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2705371/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (454871/131072) (460457/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7151/2048) (2793/131072) (by norm_num) hx5
  have hc5r : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318139969/10000000000) := cos_encl2 _ (7151/2048) (isub (-1183306343/1250000000) (-9318139969/10000000000) (imul_py (-4696680833/5000000000) (-9391229047/10000000000) pt110.1 hd5.1 (by norm_num)) (imul_nx (-36544539/5000000000) (36544539/5000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161451909/500000000) := sin_encl2 _ (7151/2048) (iadd (-726028259/2000000000) (-161451909/500000000) (imul_py (-34299791/100000000) (-27433603/80000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-40032439/2000000000) (40032439/2000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1183306343/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318139969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-726028259/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-161451909/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3052981057/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-45789337/156250000) := imul_px (-3052981057/10000000000) (-45789337/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-1170740007/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1015519529/10000000000) := imul_px (-1170740007/10000000000) (-1015519529/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (12128843/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (294791903/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (217243427/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (731477357/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1189933/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3145107/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6167/1024) (12397/524288) (by norm_num) hx6
  have hc6r : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430747067/2500000000) := cos_encl2 _ (6167/1024) (isub (9598380751/10000000000) (2430747067/2500000000) (imul_nn (4829666993/5000000000) (9662035033/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-12190647/2000000000) (12190647/2000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174310877/5000000000) := sin_encl2 _ (6167/1024) (iadd (-2806267773/10000000000) (-1174310877/5000000000) (imul_py (-64445127/250000000) (-2577084447/10000000000) pt111.2 hd6.1 (by norm_num)) (imul_px (-228462693/10000000000) (228462693/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598380751/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2430747067/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2806267773/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1174310877/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1323949909/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (689608133/2500000000) := imul_nn (1323949909/5000000000) (689608133/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-796144159/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-323956471/5000000000) := imul_px (-796144159/10000000000) (-323956471/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (346148531/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1674008169/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (72829549/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (203760443/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4270813/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (485763/262144) (499325/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (481/256) (6781/262144) (by norm_num) hx7
  have hc7r : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785073267/10000000000) := cos_encl2 _ (481/256) (isub (-131162973/400000000) (-2785073267/10000000000) (imul_py (-3032581091/10000000000) (-3031566501/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-123246617/5000000000) (123246617/5000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921505941/2000000000) := sin_encl2 _ (481/256) (iadd (1180931409/1250000000) (1921505941/2000000000) (imul_nn (9525896449/10000000000) (595567783/625000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-78445177/10000000000) (78445177/10000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-131162973/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2785073267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1180931409/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921505941/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-834722117/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-687736577/10000000000) := imul_px (-834722117/10000000000) (-687736577/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2332921677/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (489139113/2000000000) := imul_nn (2332921677/10000000000) (489139113/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1934466131/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2660279761/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1202875613/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3260737337/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (3888079/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (121415/32768) (123225/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (7645/2048) (905/32768) (by norm_num) hx8
  have hc8r : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1628988583/2000000000) := cos_encl2 _ (7645/2048) (isub (-4228014897/5000000000) (-1628988583/2000000000) (imul_py (-8302069511/10000000000) (-4149451599/5000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-153960283/10000000000) (153960283/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-667892131/1250000000) := sin_encl2 _ (7645/2048) (iadd (-90685047/156250000) (-667892131/1250000000) (imul_py (-5574553063/10000000000) (-5572426993/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-45857989/2000000000) (45857989/2000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4228014897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1628988583/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-90685047/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-667892131/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1959664337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1827224047/10000000000) := imul_px (-1959664337/10000000000) (-1827224047/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1345026501/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1498339/12500000) := imul_px (-1345026501/10000000000) (-1498339/12500000) hp8 hs8 (by norm_num)
  have hS8 : (-12599103/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (416527857/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (42428989/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2062066137/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (223691/1048576) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (7800696555684592021/256000000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5598013/1048576) (5658819/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10993/2048) (30403/1048576) (by norm_num) hx9
  have hc9r : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6323756747/10000000000) := cos_encl2 _ (10993/2048) (isub (2930707523/5000000000) (6323756747/10000000000) (imul_nn (6091305141/10000000000) (1523466663/2500000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-45978019/2000000000) (45978019/2000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3874355057/5000000000) := sin_encl2 _ (10993/2048) (iadd (-1621084173/2000000000) (-3874355057/5000000000) (imul_py (-7928731881/10000000000) (-3962699549/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-22086123/1250000000) (22086123/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930707523/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6323756747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1621084173/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3874355057/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1208204213/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (674518333/5000000000) := imul_nn (1208204213/10000000000) (674518333/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1729116153/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-19965367/125000000) := imul_px (-1729116153/10000000000) (-19965367/125000000) hp9 hs9 (by norm_num)
  have hS9 : (1183006007/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (109104619/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-167097857/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (464836777/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (415437/2097152) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (3269901090559515511/102400000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (270705/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (35/64) (16015/524288) (by norm_num) hx10
  have hc10r : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4350191999/5000000000) := cos_encl2 _ (35/64) (isub (4189353081/5000000000) (4350191999/5000000000) (imul_nn (8537552617/10000000000) (8541537543/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-31769291/2000000000) (31769291/2000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1092223367/2000000000) := sin_encl2 _ (35/64) (iadd (4936867927/10000000000) (1092223367/2000000000) (imul_nn (2598889671/5000000000) (260010271/500000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-52182283/2000000000) (52182283/2000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189353081/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4350191999/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4936867927/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1092223367/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (800565153/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (430877379/2500000000) := imul_nn (800565153/5000000000) (430877379/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (58963227/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1081824301/10000000000) := imul_nn (58963227/625000000) (1081824301/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2784136313/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (488200237/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (68755051/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (773330539/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (388509/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (17026255384498180117/512000000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481945/262144) (498535/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1915/1024) (8295/262144) (by norm_num) hx11
  have hc11r : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-528975469/2000000000) := cos_encl2 _ (1915/1024) (isub (-3251073061/10000000000) (-528975469/2000000000) (imul_py (-2948713321/10000000000) (-589447417/2000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-15117987/500000000) (15117987/500000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2412168891/2500000000) := sin_encl2 _ (1915/1024) (iadd (9457280027/10000000000) (2412168891/2500000000) (imul_nn (9550585909/10000000000) (4777684841/5000000000) pt116.2 hd11.1 (by norm_num)) (imul_nx (-46652941/5000000000) (46652941/5000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3251073061/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-528975469/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9457280027/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2412168891/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-120455851/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-23597947/500000000) := imul_px (-120455851/2000000000) (-23597947/500000000) hp11 hc11 (by norm_num)
  have hi11 : (67503287/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (893735241/5000000000) := imul_nn (67503287/400000000) (893735241/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1090928529/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (858410739/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1962602379/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (83353289/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (730905/4194304) := rpow_mid 12 (by norm_num) rp105 rp106 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (798271/262144) (815553/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (197/64) (8641/262144) (by norm_num) hx12
  have hc12r : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4976768789/5000000000) := cos_encl2 _ (197/64) (isub (-5000386359/5000000000) (-4976768789/5000000000) (imul_py (-1995973209/2000000000) (-9974444251/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-20906673/10000000000) (20906673/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1881279/19531250) := sin_encl2 _ (197/64) (iadd (60988327/2000000000) (1881279/19531250) (imul_nn (126781191/2000000000) (19820329/312500000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-2056027/62500000) (2056027/62500000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000386359/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4976768789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60988327/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1881279/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1742747971/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1668458869/10000000000) := imul_px (-1742747971/10000000000) (-1668458869/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (51115753/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (83925551/5000000000) := imul_nn (51115753/10000000000) (83925551/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (439109087/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1765184087/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (503429533/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1750991331/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2763623/16777216) := rpow_mid 13 (by norm_num) rp135 rp136 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4356917/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8579/2048) (35531/1048576) (by norm_num) hx13
  have hc13r : (-5291969817/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2351067789/5000000000) := cos_encl2 _ (8579/2048) (isub (-5291969817/10000000000) (-2351067789/5000000000) (imul_py (-2499243753/5000000000) (-4995617889/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-293482311/10000000000) (293482311/10000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8830500861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697356203/2000000000) := sin_encl2 _ (8579/2048) (iadd (-8830500861/10000000000) (-1697356203/2000000000) (imul_py (-8661127101/10000000000) (-346246191/400000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-529293/31250000) (529293/31250000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5291969817/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2351067789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8830500861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697356203/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-871718497/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-744128529/10000000000) := imul_px (-871718497/10000000000) (-744128529/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1454602199/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-335765301/2500000000) := imul_px (-1454602199/10000000000) (-335765301/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-43260941/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (510527779/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (559115933/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1079460729/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2517329/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1311653/8388608) := rpow_mid 14 (by norm_num) rp137 rp138 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (468465664223161979/12800000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1376937/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (5343/1024) (9129/262144) (by norm_num) hx14
  have hc14r : (283362113/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5146147929/10000000000) := cos_encl2 _ (5343/1024) (isub (283362113/625000000) (5146147929/10000000000) (imul_nn (241925151/500000000) (4841438717/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_nx (-76177303/2500000000) (76177303/2500000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4459242063/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575978351/10000000000) := sin_encl2 _ (5343/1024) (iadd (-4459242063/5000000000) (-8575978351/10000000000) (imul_py (-4374942033/5000000000) (-8744578411/10000000000) pt119.2 hd14.1 (by norm_num)) (imul_px (-8430003/500000000) (8430003/500000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (283362113/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5146147929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4459242063/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8575978351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (170067707/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (804657981/10000000000) := imul_nn (170067707/2500000000) (804657981/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1394505079/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-128677839/1000000000) := imul_px (-1394505079/10000000000) (-128677839/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (123830709/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1825713539/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-417694573/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (218035767/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_py (-542008707/10000000000) (-69654773/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-2901835149/2500000000) (12118019113/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1190473949/1250000000) (5632605867/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (-2625557711/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (11656788037/5000000000) := iadd (-2625557711/10000000000) (11656788037/5000000000) (iadd (-12149349303/10000000000) (602418217/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (429326147/1250000000) (12683716911/5000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-129458737/5000000000) (248006153/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-9761535553/5000000000) (-900744873/500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (21201500483/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (22574711201/5000000000) := isub (21201500483/10000000000) (22574711201/5000000000) (isub (3186603023/10000000000) (400411739/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (45/64) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (13/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-238882839/10000000000) (-19132617/1000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-19375994399/10000000000) (-278832091/156250000) hT hi14 (by norm_num)
  have hY := iadd (-9807438619/5000000000) (-9018289997/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9434107449/10000000000) (11180345463/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (180953211/5000000000) (12937303/312500000) hM hi14 (by norm_num)
  have hYI := isub (9020113753/10000000000) (10818439041/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2133789063/10000000000) (-988769531/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-483178443909/2500000000) (-962618641853/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (56339416503/10000000000) (60788574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-19439669557/1250000000) (-32742069027/2500000000) hw hr14 (by norm_num)
  have g2 := imul_px (-169539951/200000000) (-3624817183/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-81997177003/5000000000) (-69108955237/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3832606151/10000000000) (244570057/500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (247735373229/10000000000) (134758958819/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-265685311487/10000000000) (-242843972089/10000000000) g3 g4 (by norm_num)
  have hPR2 : (677071927/1250000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (8074572259/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7105410387/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (39193865693/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (677071927/1250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7105410387/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (45/64) (23/32) (3557/256) (1311653/8388608) (677071927/1250000000) (7105410387/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (2456167034310866109/256000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3471971/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (425/128) (9629/1048576) (by norm_num) hx2
  have hc2r : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38374927/39062500) := cos_encl2 _ (425/128) (isub (-9857045211/10000000000) (-38374927/39062500) (imul_py (-123009009/125000000) (-9840305803/10000000000) pt88.1 hd2.1 (by norm_num)) (imul_nx (-16324491/10000000000) (16324491/10000000000) pt88.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-421814489/2500000000) := sin_encl2 _ (425/128) (iadd (-1868066211/10000000000) (-421814489/2500000000) (imul_py (-1777699561/10000000000) (-888812303/5000000000) pt88.2 hd2.1 (by norm_num)) (imul_nx (-1807333/200000000) (1807333/200000000) pt88.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9857045211/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-38374927/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1868066211/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-421814489/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2994687711/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5841372879/10000000000) := imul_px (-2994687711/5000000000) (-5841372879/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1135081519/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1003249349/10000000000) := imul_px (-1135081519/10000000000) (-1003249349/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2005312289/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4158627121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1135081519/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1003249349/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (3892932644892145243/256000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2768453/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5437/2048) (15291/1048576) (by norm_num) hx3
  have hc3r : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8769150061/10000000000) := cos_encl2 _ (5437/2048) (isub (-1113315859/1250000000) (-8769150061/10000000000) (imul_py (-8838308341/10000000000) (-552335537/625000000) pt89.1 hd3.1 (by norm_num)) (imul_px (-68218531/10000000000) (68218531/10000000000) pt89.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4806952263/10000000000) := sin_encl2 _ (5437/2048) (iadd (4548683227/10000000000) (4806952263/10000000000) (imul_nn (4677569043/10000000000) (4678066447/10000000000) pt89.2 hd3.1 (by norm_num)) (imul_nx (-16110727/1250000000) (16110727/1250000000) pt89.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113315859/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8769150061/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548683227/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4806952263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4043687921/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-480868619/1250000000) := imul_px (-4043687921/10000000000) (-480868619/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1995467297/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2182423641/10000000000) := imul_nn (1995467297/10000000000) (2182423641/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-33063343/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (311678169/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (430192889/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (294793573/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (4912334068625027673/256000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355507/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (183/512) (19277/1048576) (by norm_num) hx4
  have hc4r : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (589521089/625000000) := cos_encl2 _ (183/512) (isub (581382369/625000000) (589521089/625000000) (imul_nn (4683218067/5000000000) (4684009597/5000000000) pt90.1 hd4.1 (by norm_num)) (imul_px (-6431823/1000000000) (6431823/1000000000) pt90.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3670823539/10000000000) := sin_encl2 _ (183/512) (iadd (3325789373/10000000000) (3670823539/10000000000) (imul_nn (3498010849/10000000000) (3498602063/10000000000) pt90.2 hd4.1 (by norm_num)) (imul_px (-43055369/2500000000) (43055369/2500000000) pt90.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (581382369/625000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (589521089/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3325789373/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3670823539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1644396941/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1741240931/5000000000) := imul_nn (1644396941/5000000000) (1741240931/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1175843593/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (338823131/2500000000) := imul_nn (1175843593/10000000000) (338823131/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3255730539/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3794160031/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2036229371/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9900261/39062500) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (11406086485413854529/512000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1797235/524288) (1819533/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (883/256) (11149/524288) (by norm_num) hx5
  have hc5r : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946400591/1000000000) := cos_encl2 _ (883/256) (isub (-1199367567/1250000000) (-946400591/1000000000) (imul_py (-74457427/78125000) (-952839579/1000000000) pt91.1 hd5.1 (by norm_num)) (imul_nx (-1609747/250000000) (1609747/250000000) pt91.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2824618237/10000000000) := sin_encl2 _ (883/256) (iadd (-646127551/2000000000) (-2824618237/10000000000) (imul_py (-302797031/1000000000) (-1513642841/5000000000) pt91.2 hd5.1 (by norm_num)) (imul_nx (-40533489/2000000000) (40533489/2000000000) pt91.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199367567/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-946400591/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-646127551/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2824618237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1508786547/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-176899769/625000000) := imul_px (-1508786547/5000000000) (-176899769/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1984421/19531250) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-844757399/10000000000) := imul_px (-1984421/19531250) (-844757399/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (47631489/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (963763727/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1020205819/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1689709417/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (12698199358412606527/512000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (780053/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12237/2048) (3115/131072) (by norm_num) hx6
  have hc6r : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (384048721/400000000) := cos_encl2 _ (12237/2048) (isub (9454395067/10000000000) (384048721/400000000) (imul_nn (297701907/312500000) (2382288017/2500000000) pt92.1 hd6.1 (by norm_num)) (imul_nx (-72065957/10000000000) (72065957/10000000000) pt92.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-701261709/2500000000) := sin_encl2 _ (12237/2048) (iadd (-325883453/1000000000) (-701261709/2500000000) (imul_py (-379046107/1250000000) (-303151251/1000000000) pt92.2 hd6.1 (by norm_num)) (imul_px (-113232837/5000000000) (113232837/5000000000) pt92.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9454395067/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (384048721/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-325883453/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-701261709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2466153147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2648685397/10000000000) := imul_nn (2466153147/10000000000) (2648685397/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-899013793/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-73168881/1000000000) := imul_px (-899013793/10000000000) (-73168881/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (42254853/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (903112281/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (60596013/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (958020607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (13790665226348383973/512000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (472333/262144) (485875/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3743/2048) (6771/262144) (by norm_num) hx7
  have hc7r : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2289590757/10000000000) := cos_encl2 _ (3743/2048) (isub (-1395039537/5000000000) (-2289590757/10000000000) (imul_py (-1270129301/5000000000) (-2539411229/10000000000) pt93.1 hd7.1 (by norm_num)) (imul_px (-31227559/1250000000) (31227559/1250000000) pt93.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737587409/10000000000) := sin_encl2 _ (3743/2048) (iadd (480156739/500000000) (9737587409/10000000000) (imul_nn (9668747921/10000000000) (2417993567/2500000000) pt93.2 hd7.1 (by norm_num)) (imul_nx (-65613141/10000000000) (65613141/10000000000) pt93.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1395039537/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2289590757/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (480156739/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9737587409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-344486763/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-532027471/10000000000) := imul_px (-344486763/5000000000) (-532027471/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2231460577/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2404569817/10000000000) := imul_nn (2231460577/10000000000) (2404569817/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1007668533/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3080421653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2352652603/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (420323803/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (14737002205878371387/512000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913739/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1883/512) (14453/524288) (by norm_num) hx8
  have hc8r : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452775109/10000000000) := cos_encl2 _ (1883/512) (isub (-873767781/1000000000) (-8452775109/10000000000) (imul_py (-8596859723/10000000000) (-2148398299/2500000000) pt94.1 hd8.1 (by norm_num)) (imul_nx (-140818087/10000000000) (140818087/10000000000) pt94.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869299123/10000000000) := sin_encl2 _ (1883/512) (iadd (-2672608899/5000000000) (-4869299123/10000000000) (imul_py (-5108228941/10000000000) (-255314399/500000000) pt94.2 hd8.1 (by norm_num)) (imul_nx (-236988857/10000000000) (236988857/10000000000) pt94.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-873767781/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452775109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2672608899/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869299123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-490049973/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-444243991/2500000000) := imul_px (-490049973/2500000000) (-444243991/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-599569793/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-511821703/5000000000) := imul_px (-599569793/5000000000) (-511821703/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (27568587/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1303445689/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1153513017/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1169473509/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (3892932644893789427/128000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2768453/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5437/1024) (15291/524288) (by norm_num) hx9
  have hc9r : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5864313429/10000000000) := cos_encl2 _ (5437/1024) (isub (2689786371/5000000000) (5864313429/10000000000) (imul_nn (2810373653/5000000000) (1124627773/2000000000) pt95.1 hd9.1 (by norm_num)) (imul_nx (-60293641/2500000000) (60293641/2500000000) pt95.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324068857/400000000) := sin_encl2 _ (5437/1024) (iadd (-8433239091/10000000000) (-324068857/400000000) (imul_py (-8269238739/10000000000) (-8265721777/10000000000) pt95.2 hd9.1 (by norm_num)) (imul_px (-5125011/312500000) (5125011/312500000) pt95.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2689786371/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5864313429/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8433239091/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-324068857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1035298383/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1208803401/10000000000) := imul_nn (1035298383/10000000000) (1208803401/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-6953331/40000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1559175699/10000000000) := imul_px (-6953331/40000000) (-1559175699/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1090435557/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (251224909/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-584819733/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (779771319/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (1631842055404217057/51200000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (29881/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (249/512) (1991/65536) (by norm_num) hx10
  have hc10r : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8982541953/10000000000) := cos_encl2 _ (249/512) (isub (8694478033/10000000000) (8982541953/10000000000) (imul_nn (70691761/80000000) (8840549861/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-35498023/2500000000) (35498023/2500000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (617800897/1250000000) := sin_encl2 _ (249/512) (iadd (4403094083/10000000000) (617800897/1250000000) (imul_nn (467167219/1000000000) (4673829069/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-268578107/10000000000) (268578107/10000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8694478033/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8982541953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4403094083/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (617800897/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1546119687/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1716523089/10000000000) := imul_nn (1546119687/10000000000) (1716523089/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (391496213/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (94447163/1000000000) := imul_nn (391496213/5000000000) (94447163/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (659138811/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4228772179/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (198172693/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1724242949/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (8496941899157707379/256000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (116313/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (925/512) (2087/65536) (by norm_num) hx11
  have hc11r : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25322747/125000000) := cos_encl2 _ (925/512) (isub (-1323137663/5000000000) (-25322747/125000000) (imul_py (-1168319973/5000000000) (-116772757/500000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-15481769/500000000) (15481769/500000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391903383/400000000) := sin_encl2 _ (925/512) (iadd (4821916679/5000000000) (391903383/400000000) (imul_nn (4859121937/5000000000) (9723174059/10000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-18602629/2500000000) (18602629/2500000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1323137663/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-25322747/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4821916679/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (391903383/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-472209189/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-83848623/2500000000) := imul_px (-472209189/10000000000) (-83848623/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1596631969/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (218538743/1250000000) := imul_nn (1596631969/10000000000) (218538743/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (432869211/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3893377687/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (897402331/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3472552893/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2602157/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2812281/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (17610533427040915481/512000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (390495/131072) (399137/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6169/2048) (4321/131072) (by norm_num) hx12
  have hc12r : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9868489791/10000000000) := cos_encl2 _ (6169/2048) (isub (-4979474329/5000000000) (-9868489791/10000000000) (imul_py (-9916413509/10000000000) (-495551247/500000000) pt98.1 hd12.1 (by norm_num)) (imul_px (-42535149/10000000000) (42535149/10000000000) pt98.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1617159823/10000000000) := sin_encl2 _ (6169/2048) (iadd (60164847/625000000) (1617159823/10000000000) (imul_nn (1289548127/10000000000) (40320289/312500000) pt98.2 hd12.1 (by norm_num)) (imul_nx (-13076423/400000000) (13076423/400000000) pt98.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4979474329/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9868489791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (60164847/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1617159823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1669368869/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-765304559/5000000000) := imul_px (-1669368869/10000000000) (-765304559/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (149305703/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (16942277/625000000) := imul_nn (149305703/10000000000) (16942277/625000000) hp12 hs12 (by norm_num)
  have hS12 : (247488593/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2362768569/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (388822073/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (149745173/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2450541/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2655055/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (18177796096323265113/512000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (544681/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8441/2048) (4457/131072) (by norm_num) hx13
  have hc13r : (-1463178939/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-660586397/1250000000) := cos_encl2 _ (8441/2048) (isub (-1463178939/2500000000) (-660586397/1250000000) (imul_py (-2785156843/5000000000) (-2783546623/5000000000) pt99.1 hd13.1 (by norm_num)) (imul_nx (-28240207/1000000000) (28240207/1000000000) pt99.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8494328661/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-405534949/500000000) := sin_encl2 _ (8441/2048) (iadd (-8494328661/10000000000) (-405534949/500000000) (imul_py (-1038114317/1250000000) (-1660022621/2000000000) pt99.2 hd13.1 (by norm_num)) (imul_nx (-1515313/80000000) (1515313/80000000) pt99.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1463178939/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-660586397/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8494328661/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-405534949/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-463106699/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-385950577/5000000000) := imul_px (-463106699/5000000000) (-385950577/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1344258177/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-11846781/100000000) := imul_px (-1344258177/10000000000) (-11846781/100000000) hp13 hs13 (by norm_num)
  have hS13 : (-107809053/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (318173483/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (149963047/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (102358049/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2318053/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1258667/8388608) := rpow_mid 14 (by norm_num) rp139 rp140 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (233787491187208573/6400000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670163/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10543/2048) (4589/131072) (by norm_num) hx14
  have hc14r : (194958693/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4536608193/10000000000) := cos_encl2 _ (10543/2048) (isub (194958693/500000000) (4536608193/10000000000) (imul_nn (4216598067/10000000000) (2109591993/5000000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-317424207/10000000000) (317424207/10000000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9214057179/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89130623/100000000) := sin_encl2 _ (10543/2048) (iadd (-9214057179/10000000000) (-89130623/100000000) (imul_py (-4533169049/5000000000) (-9060781381/10000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-147719081/10000000000) (147719081/10000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (194958693/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4536608193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9214057179/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-89130623/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (134684021/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10635851/156250000) := imul_nn (134684021/2500000000) (10635851/156250000) hp14 hc14 (by norm_num)
  have hi14 : (-1382521357/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1231488633/10000000000) := imul_px (-1382521357/10000000000) (-1231488633/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (3359371/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2271561879/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-782669169/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (20741603/156250000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2201157/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2395547/16777216) := rpow_mid 15 (by norm_num) rp142 rp143 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (19191951775204707577/512000000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3181507/524288) (3219005/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12501/2048) (18749/524288) (by norm_num) hx15
  have hc15r : (4884936407/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4951816843/5000000000) := cos_encl2 _ (12501/2048) (isub (4884936407/5000000000) (4951816843/5000000000) (imul_nn (4916803667/5000000000) (4919949583/5000000000) pt141.1 hd15.1 (by norm_num)) (imul_nx (-1593363/250000000) (1593363/250000000) pt141.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2134124849/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-357304587/2500000000) := sin_encl2 _ (12501/2048) (iadd (-2134124849/10000000000) (-357304587/2500000000) (imul_py (-8911207/50000000) (-1781101797/10000000000) pt141.2 hd15.1 (by norm_num)) (imul_px (-351883449/10000000000) (351883449/10000000000) pt141.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4884936407/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4951816843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2134124849/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-357304587/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (80112457/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (707048773/5000000000) := imul_nn (80112457/625000000) (707048773/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-304722571/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-46878069/2500000000) := imul_px (-304722571/10000000000) (-46878069/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (86831199/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (147426377/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-54369587/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (284987579/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1048575/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2286963/16777216) := rpow_mid 16 (by norm_num) rp145 rp146 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (9824668137253336627/256000000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (355507/524288) (394061/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (183/256) (19277/524288) (by norm_num) hx16
  have hc16r : (7305838277/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7792970487/10000000000) := cos_encl2 _ (183/256) (isub (7305838277/10000000000) (7792970487/10000000000) (imul_nn (7546852041/10000000000) (7551956723/10000000000) pt144.1 hd16.1 (by norm_num)) (imul_px (-60253441/2500000000) (60253441/2500000000) pt144.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (313644671/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3416332147/5000000000) := sin_encl2 _ (183/256) (iadd (313644671/500000000) (3416332147/5000000000) (imul_nn (327528173/500000000) (3277497127/5000000000) pt144.2 hd16.1 (by norm_num)) (imul_px (-6941751/250000000) (6941751/250000000) pt144.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7305838277/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7792970487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (313644671/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3416332147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (913228913/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1062287997/10000000000) := imul_nn (913228913/10000000000) (1062287997/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (784110929/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (465692593/5000000000) := imul_nn (784110929/10000000000) (465692593/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2302528097/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2373973711/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-303280811/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1035667751/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2003931/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2189451/16777216) := rpow_mid 17 (by norm_num) rp148 rp149 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (5019745742329935253/128000000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (198921/131072) (208759/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3185/2048) (4919/131072) (by norm_num) hx17
  have hc17r : (-54788757/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (531443237/10000000000) := cos_encl2 _ (3185/2048) (isub (-54788757/2500000000) (531443237/10000000000) (imul_nn (31217821/2000000000) (2440611/156250000) pt147.1 hd17.1 (by norm_num)) (imul_px (-375244133/10000000000) (375244133/10000000000) pt147.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1997175351/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004642013/10000000000) := sin_encl2 _ (3185/2048) (iadd (1997175351/2000000000) (10004642013/10000000000) (imul_nn (7993391/8000000) (4999390009/5000000000) pt147.2 hd17.1 (by norm_num)) (imul_px (-1172399/2000000000) (1172399/2000000000) pt147.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-54788757/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (531443237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1997175351/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10004642013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-28600049/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (69354113/10000000000) := imul_px (-28600049/10000000000) (69354113/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (596374511/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1305620281/10000000000) := imul_nn (596374511/5000000000) (1305620281/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (142120503/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (963460307/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (889468211/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3376955783/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1354866057/10000000000) (-142120503/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (12311838303/10000000000) (46832176831/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-486200833/10000000000) (1179019921/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (10470771413/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (2372135737/500000000) := iadd (10470771413/10000000000) (2372135737/500000000) (iadd (5478486123/5000000000) (46263694819/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7868812537/2500000000) (33403564013/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-474884407/5000000000) (-55591763/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (10138366687/5000000000) (22195544777/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (9502072423/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (23740081733/5000000000) := isub (9502072423/10000000000) (23740081733/5000000000) (isub (79244043/25000000) (1693922421/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3901169/2000000000) (2010941/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3301957937/2000000000) (18106556261/10000000000) hT hi17 (by norm_num)
  have hY := iadd (51532137/31250000) (724584001/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-99157543/2500000000) (480907109/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-73441141/2000000000) (-59637451/2000000000) hM hi17 (by norm_num)
  have hYI := isub (-98442917/10000000000) (1329019923/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385073823929/2000000000) (-1917750282287/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3784866333/625000000) (69340820313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-53412907/40000000) (5506565117/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (7223032987/10000000000) (9053278131/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-6130193763/10000000000) (909990203/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-99157543/5000000000) (480907109/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-125690048551/5000000000) (-228739477363/10000000000) hw hi17 (by norm_num)
  have hZI := isub (228541162277/10000000000) (251861004211/10000000000) g3 g4 (by norm_num)
  have hPR2 : (138342143/1000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (39268944601/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2489465569/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (48763997691/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (138342143/1000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2489465569/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (23/32) (3/4) (14201/1024) (2189451/16777216) (138342143/1000000000) (2489465569/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c95
end EM

#print axioms EM.RB2_H_c95.tile0
#print axioms EM.RB2_H_c95.tile1
#print axioms EM.RB2_H_c95.tile2
#print axioms EM.RB2_H_c95.tile3
#print axioms EM.RB2_H_c95.tile4
#print axioms EM.RB2_H_c95.tile5
#print axioms EM.RB2_H_c95.tile6
#print axioms EM.RB2_H_c95.tile7
#print axioms EM.RB2_H_c95.tile8
#print axioms EM.RB2_H_c95.tile9
