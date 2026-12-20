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
namespace RB2_H_c97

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

theorem pt0 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (81/128) 81 128 (10819925/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 80 128 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9182263407/10000000000) ≤ Real.cos (175/64) ∧ Real.cos (175/64) ≤ (-4591131703/5000000000)) ∧ ((792112081/2000000000) ≤ Real.sin (175/64) ∧ Real.sin (175/64) ≤ (1980280203/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (81/128) 81 128 (1046409/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 80 128 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4484675733/5000000000) ≤ Real.cos (469/1024) ∧ Real.cos (469/1024) ≤ (8969351467/10000000000)) ∧ ((176864849/400000000) ≤ Real.sin (469/1024) ∧ Real.sin (469/1024) ≤ (2210810613/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (81/128) 81 128 (6977963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 80 128 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4556583561/5000000000) ≤ Real.cos (7303/2048) ∧ Real.cos (7303/2048) ≤ (-9113167121/10000000000)) ∧ ((-51463253/125000000) ≤ Real.sin (7303/2048) ∧ Real.sin (7303/2048) ≤ (-4117060239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (81/128) 81 128 (6059025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 80 128 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9841634943/10000000000) ≤ Real.cos (12503/2048) ∧ Real.cos (12503/2048) ≤ (76887773/78125000)) ∧ ((-443157819/2500000000) ≤ Real.sin (12503/2048) ∧ Real.sin (12503/2048) ≤ (-70905251/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (81/128) 81 128 (5398783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 80 128 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-775065473/2000000000) ≤ Real.cos (63/32) ∧ Real.cos (63/32) ≤ (-968831841/2500000000)) ∧ ((9218559421/10000000000) ≤ Real.sin (63/32) ∧ Real.sin (63/32) ≤ (4609279711/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (81/128) 81 128 (4897011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 80 128 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1546278141/2000000000) ≤ Real.cos (7841/2048) ∧ Real.cos (7841/2048) ≤ (-483211919/625000000)) ∧ ((-1268473063/2000000000) ≤ Real.sin (7841/2048) ∧ Real.sin (7841/2048) ≤ (-3171182657/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (81/128) 81 128 (4500213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 80 128 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1716585723/2500000000) ≤ Real.cos (11201/2048) ∧ Real.cos (11201/2048) ≤ (6866342893/10000000000)) ∧ ((-7270029937/10000000000) ≤ Real.sin (11201/2048) ∧ Real.sin (11201/2048) ≤ (-454376871/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (81/128) 81 128 (2088493/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 80 128 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((397035003/500000000) ≤ Real.cos (669/1024) ∧ Real.cos (669/1024) ≤ (7940700061/10000000000)) ∧ ((6078263119/10000000000) ≤ Real.sin (669/1024) ∧ Real.sin (669/1024) ≤ (75978289/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (81/128) 81 128 (3907573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 80 128 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3987567083/10000000000) ≤ Real.cos (4057/2048) ∧ Real.cos (4057/2048) ≤ (-1993783541/5000000000)) ∧ ((4585283763/5000000000) ≤ Real.sin (4057/2048) ∧ Real.sin (4057/2048) ≤ (9170567527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (81/128) 81 128 (919715/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 80 128 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (81/128) 81 128 (3481771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 80 128 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-787618009/2000000000) ≤ Real.cos (4411/1024) ∧ Real.cos (4411/1024) ≤ (-984522511/2500000000)) ∧ ((-287247591/312500000) ≤ Real.sin (4411/1024) ∧ Real.sin (4411/1024) ≤ (-9191922911/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (81/128) 81 128 (827451/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 80 128 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((5866908901/10000000000) ≤ Real.cos (10935/2048) ∧ Real.cos (10935/2048) ≤ (2933454451/5000000000)) ∧ ((-8098109653/10000000000) ≤ Real.sin (10935/2048) ∧ Real.sin (10935/2048) ≤ (-2024527413/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (81/128) 81 128 (3158169/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 80 128 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((399941467/400000000) ≤ Real.cos (12903/2048) ∧ Real.cos (12903/2048) ≤ (2499634169/2500000000)) ∧ ((17106827/1000000000) ≤ Real.sin (12903/2048) ∧ Real.sin (12903/2048) ≤ (171068271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (81/128) 81 128 (755813/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 80 128 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3044926573/5000000000) ≤ Real.cos (469/512) ∧ Real.cos (469/512) ≤ (6089853147/10000000000)) ∧ ((1586362993/2000000000) ≤ Real.sin (469/512) ∧ Real.sin (469/512) ≤ (3965907483/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (81/128) 81 128 (2902267/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2965823/16777216) :=
  rpow_hi 16 (by norm_num) (5/8) 80 128 (2965823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2942597/15625000) ≤ Real.cos (3605/2048) ∧ Real.cos (3605/2048) ≤ (-1883262079/10000000000)) ∧ ((1964213063/2000000000) ≤ Real.sin (3605/2048) ∧ Real.sin (3605/2048) ≤ (2455266329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (81/128) 81 128 (2793033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1427775/8388608) :=
  rpow_hi 17 (by norm_num) (5/8) 80 128 (1427775/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2084346437/2500000000) ≤ Real.cos (1309/512) ∧ Real.cos (1309/512) ≤ (-8337385747/10000000000)) ∧ ((5521593873/10000000000) ≤ Real.sin (1309/512) ∧ Real.sin (1309/512) ≤ (2760796937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (81/128) 81 128 (673453/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2755339/16777216) :=
  rpow_hi 18 (by norm_num) (5/8) 80 128 (2755339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9859248957/10000000000) ≤ Real.cos (3389/1024) ∧ Real.cos (3389/1024) ≤ (-2464812239/2500000000)) ∧ ((-1671888159/10000000000) ≤ Real.sin (3389/1024) ∧ Real.sin (3389/1024) ≤ (-835944079/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (81/128) 81 128 (650801/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1331893/8388608) :=
  rpow_hi 19 (by norm_num) (5/8) 80 128 (1331893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1270702359/2000000000) ≤ Real.cos (8241/2048) ∧ Real.cos (8241/2048) ≤ (-3176755897/5000000000)) ∧ ((-1930558337/2500000000) ≤ Real.sin (8241/2048) ∧ Real.sin (8241/2048) ≤ (-7722233347/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (81/128) 81 128 (2520063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (80617/524288) :=
  rpow_hi 20 (by norm_num) (5/8) 80 128 (80617/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-17551173/2000000000) ≤ Real.cos (9633/2048) ∧ Real.cos (9633/2048) ≤ (-10969483/1250000000)) ∧ ((-4999807469/5000000000) ≤ Real.sin (9633/2048) ∧ Real.sin (9633/2048) ≤ (-9999614937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-((81/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (81/128) 81 128 (2443445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2502265/16777216) :=
  rpow_hi 21 (by norm_num) (5/8) 80 128 (2502265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 82 128 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (5409965/8388608) :=
  rpow_hi 2 (by norm_num) (81/128) 81 128 (5409965/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 82 128 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (8371277/16777216) :=
  rpow_hi 3 (by norm_num) (81/128) 81 128 (8371277/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 82 128 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((4:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (436123/1048576) :=
  rpow_hi 4 (by norm_num) (81/128) 81 128 (436123/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 82 128 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3029515/8388608) :=
  rpow_hi 5 (by norm_num) (81/128) 81 128 (3029515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 82 128 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1349697/4194304) :=
  rpow_hi 6 (by norm_num) (81/128) 81 128 (1349697/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 82 128 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (612127/2097152) :=
  rpow_hi 7 (by norm_num) (81/128) 81 128 (612127/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 82 128 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((8:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2250109/8388608) :=
  rpow_hi 8 (by norm_num) (81/128) 81 128 (2250109/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 82 128 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (4176991/16777216) :=
  rpow_hi 9 (by norm_num) (81/128) 81 128 (4176991/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 82 128 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((10:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1953789/8388608) :=
  rpow_hi 10 (by norm_num) (81/128) 81 128 (1953789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 82 128 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3678865/16777216) :=
  rpow_hi 11 (by norm_num) (81/128) 81 128 (3678865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 82 128 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((12:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (217611/1048576) :=
  rpow_hi 12 (by norm_num) (81/128) 81 128 (217611/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 82 128 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3309809/16777216) :=
  rpow_hi 13 (by norm_num) (81/128) 81 128 (3309809/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 82 128 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((14:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1579087/8388608) :=
  rpow_hi 14 (by norm_num) (81/128) 81 128 (1579087/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 82 128 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((15:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (3023257/16777216) :=
  rpow_hi 15 (by norm_num) (81/128) 81 128 (3023257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (41/64) 82 128 (2840077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((16:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (11337/65536) :=
  rpow_hi 16 (by norm_num) (81/128) 81 128 (11337/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (41/64) 82 128 (1365945/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((17:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1396519/8388608) :=
  rpow_hi 17 (by norm_num) (81/128) 81 128 (1396519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (41/64) 82 128 (2633665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((18:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2693817/16777216) :=
  rpow_hi 18 (by norm_num) (81/128) 81 128 (2693817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (41/64) 82 128 (2544005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((19:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (2603209/16777216) :=
  rpow_hi 19 (by norm_num) (81/128) 81 128 (2603209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-4054626771/10000000000) ≤ Real.cos (509/256) ∧ Real.cos (509/256) ≤ (-405462677/1000000000)) ∧ ((9141116001/10000000000) ≤ Real.sin (509/256) ∧ Real.sin (509/256) ≤ (4570558001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-7599706043/10000000000) ≤ Real.cos (7883/2048) ∧ Real.cos (7883/2048) ≤ (-3799853021/5000000000)) ∧ ((-6499574453/10000000000) ≤ Real.sin (7883/2048) ∧ Real.sin (7883/2048) ≤ (-1624893613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((7020938309/10000000000) ≤ Real.cos (11245/2048) ∧ Real.cos (11245/2048) ≤ (702093831/1000000000)) ∧ ((-356042221/500000000) ≤ Real.sin (11245/2048) ∧ Real.sin (11245/2048) ≤ (-7120844419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-2100693707/5000000000) ≤ Real.cos (4105/2048) ∧ Real.cos (4105/2048) ≤ (-4201387413/10000000000)) ∧ ((9074598823/10000000000) ≤ Real.sin (4105/2048) ∧ Real.sin (4105/2048) ≤ (1134324853/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-99713669/100000000) ≤ Real.cos (6589/2048) ∧ Real.cos (6589/2048) ≤ (-9971366899/10000000000)) ∧ ((-189050613/2500000000) ≤ Real.sin (6589/2048) ∧ Real.sin (6589/2048) ≤ (-756202451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-3707992283/10000000000) ≤ Real.cos (8873/2048) ∧ Real.cos (8873/2048) ≤ (-1853996141/5000000000)) ∧ ((-9287130517/10000000000) ≤ Real.sin (8873/2048) ∧ Real.sin (8873/2048) ≤ (-2321782629/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((6078369233/10000000000) ≤ Real.cos (10989/2048) ∧ Real.cos (10989/2048) ≤ (3039184617/5000000000)) ∧ ((-3970309417/5000000000) ≤ Real.sin (10989/2048) ∧ Real.sin (10989/2048) ≤ (-7940618833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((9990345601/10000000000) ≤ Real.cos (45/1024) ∧ Real.cos (45/1024) ≤ (4995172801/5000000000)) ∧ ((219655847/5000000000) ≤ Real.sin (45/1024) ∧ Real.sin (45/1024) ≤ (87862339/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((1467679529/2500000000) ≤ Real.cos (483/512) ∧ Real.cos (483/512) ≤ (5870718117/10000000000)) ∧ ((809534859/1000000000) ≤ Real.sin (483/512) ∧ Real.sin (483/512) ≤ (8095348591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-9712801169/10000000000) ≤ Real.cos (3463/1024) ∧ Real.cos (3463/1024) ≤ (-607050073/625000000)) ∧ ((-2379389303/10000000000) ≤ Real.sin (3463/1024) ∧ Real.sin (3463/1024) ≤ (-1189694651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-9252314127/10000000000) ≤ Real.cos (5637/2048) ∧ Real.cos (5637/2048) ≤ (-4626157063/5000000000)) ∧ ((237127037/625000000) ≤ Real.sin (5637/2048) ∧ Real.sin (5637/2048) ≤ (3794032593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((1773105159/2000000000) ≤ Real.cos (985/2048) ∧ Real.cos (985/2048) ≤ (2216381449/2500000000)) ∧ ((4626278457/10000000000) ≤ Real.sin (985/2048) ∧ Real.sin (985/2048) ≤ (2313139229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-9001456717/10000000000) ≤ Real.cos (7357/2048) ∧ Real.cos (7357/2048) ≤ (-2250364179/2500000000)) ∧ ((-2177944959/5000000000) ≤ Real.sin (7357/2048) ∧ Real.sin (7357/2048) ≤ (-4355889917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((9890060029/10000000000) ≤ Real.cos (3141/512) ∧ Real.cos (3141/512) ≤ (989006003/1000000000)) ∧ ((-73937687/500000000) ≤ Real.sin (3141/512) ∧ Real.sin (3141/512) ≤ (-1478753739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-2085173119/5000000000) ≤ Real.cos (2049/1024) ∧ Real.cos (2049/1024) ≤ (-4170346237/10000000000)) ∧ ((9088905999/10000000000) ≤ Real.sin (2049/1024) ∧ Real.sin (2049/1024) ≤ (4544453/5000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-234691787/312500000) ≤ Real.cos (7911/2048) ∧ Real.cos (7911/2048) ≤ (-7510137183/10000000000)) ∧ ((-3301433003/5000000000) ≤ Real.sin (7911/2048) ∧ Real.sin (7911/2048) ≤ (-1320573201/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((1781122643/2500000000) ≤ Real.cos (11275/2048) ∧ Real.cos (11275/2048) ≤ (7124490573/10000000000)) ∧ ((-438577397/625000000) ≤ Real.sin (11275/2048) ∧ Real.sin (11275/2048) ≤ (-7017238351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((3851750611/5000000000) ≤ Real.cos (177/256) ∧ Real.cos (177/256) ≤ (7703501223/10000000000)) ∧ ((6376211171/10000000000) ≤ Real.sin (177/256) ∧ Real.sin (177/256) ≤ (1594052793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-4342659397/10000000000) ≤ Real.cos (4137/2048) ∧ Real.cos (4137/2048) ≤ (-1085664849/2500000000)) ∧ ((9007847099/10000000000) ≤ Real.sin (4137/2048) ∧ Real.sin (4137/2048) ≤ (90078471/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-354874293/1000000000) ≤ Real.cos (2227/512) ∧ Real.cos (2227/512) ≤ (-3548742929/10000000000)) ∧ ((-4674570131/5000000000) ≤ Real.sin (2227/512) ∧ Real.sin (2227/512) ≤ (-9349140261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((6213178951/10000000000) ≤ Real.cos (689/128) ∧ Real.cos (689/128) ≤ (776647369/1250000000)) ∧ ((-7835585959/10000000000) ≤ Real.sin (689/128) ∧ Real.sin (689/128) ≤ (-3917792979/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((228780381/400000000) ≤ Real.cos (985/1024) ∧ Real.cos (985/1024) ≤ (2859754763/5000000000)) ∧ ((8202878201/10000000000) ≤ Real.sin (985/1024) ∧ Real.sin (985/1024) ≤ (4101439101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-2341387311/10000000000) ≤ Real.cos (3701/2048) ∧ Real.cos (3701/2048) ≤ (-234138731/1000000000)) ∧ ((9722031961/10000000000) ≤ Real.sin (3701/2048) ∧ Real.sin (3701/2048) ≤ (4861015981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-1943485977/2000000000) ≤ Real.cos (3461/1024) ∧ Real.cos (3461/1024) ≤ (-2429357471/2500000000)) ∧ ((-1180207231/5000000000) ≤ Real.sin (3461/1024) ∧ Real.sin (3461/1024) ≤ (-2360414461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-4619646111/5000000000) ≤ Real.cos (2815/1024) ∧ Real.cos (2815/1024) ≤ (-9239292221/10000000000)) ∧ ((3825634489/10000000000) ≤ Real.sin (2815/1024) ∧ Real.sin (2815/1024) ≤ (382563449/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((177715409/200000000) ≤ Real.cos (61/128) ∧ Real.cos (61/128) ≤ (8885770451/10000000000)) ∧ ((2293637041/5000000000) ≤ Real.sin (61/128) ∧ Real.sin (61/128) ≤ (4587274083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-4512361329/5000000000) ≤ Real.cos (3673/1024) ∧ Real.cos (3673/1024) ≤ (-9024722657/10000000000)) ∧ ((-1076869913/2500000000) ≤ Real.sin (3673/1024) ∧ Real.sin (3673/1024) ≤ (-4307479651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((2470306433/2500000000) ≤ Real.cos (1569/256) ∧ Real.cos (1569/256) ≤ (9881225733/10000000000)) ∧ ((-307335519/2000000000) ≤ Real.sin (1569/256) ∧ Real.sin (1569/256) ≤ (-768338797/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-4112569357/10000000000) ≤ Real.cos (4085/2048) ∧ Real.cos (4085/2048) ≤ (-1028142339/2500000000)) ∧ ((9115194637/10000000000) ≤ Real.sin (4085/2048) ∧ Real.sin (4085/2048) ≤ (4557597319/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-3777549069/5000000000) ≤ Real.cos (7897/2048) ∧ Real.cos (7897/2048) ≤ (-7555098137/10000000000)) ∧ ((-3275686651/5000000000) ≤ Real.sin (7897/2048) ∧ Real.sin (7897/2048) ≤ (-6551373301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((141458083/200000000) ≤ Real.cos (2815/512) ∧ Real.cos (2815/512) ≤ (7072904151/10000000000)) ∧ ((-7069230997/10000000000) ≤ Real.sin (2815/512) ∧ Real.sin (2815/512) ≤ (-1767307749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((3876539887/5000000000) ≤ Real.cos (175/256) ∧ Real.cos (175/256) ≤ (310123191/400000000)) ∧ ((1263166719/2000000000) ≤ Real.sin (175/256) ∧ Real.sin (175/256) ≤ (1578958399/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-4272153781/10000000000) ≤ Real.cos (4121/2048) ∧ Real.cos (4121/2048) ≤ (-213607689/500000000)) ∧ ((2260374721/2500000000) ≤ Real.sin (4121/2048) ∧ Real.sin (4121/2048) ≤ (1808299777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-79717971/80000000) ≤ Real.cos (3303/1024) ∧ Real.cos (3303/1024) ≤ (-4982373187/5000000000)) ∧ ((-167789117/2000000000) ≤ Real.sin (3303/1024) ∧ Real.sin (3303/1024) ≤ (-52434099/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-906556237/2500000000) ≤ Real.cos (8891/2048) ∧ Real.cos (8891/2048) ≤ (-3626224947/10000000000)) ∧ ((-9319361171/10000000000) ≤ Real.sin (8891/2048) ∧ Real.sin (8891/2048) ≤ (-931936117/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((6147924161/10000000000) ≤ Real.cos (11007/2048) ∧ Real.cos (11007/2048) ≤ (3073962081/5000000000)) ∧ ((-394344483/500000000) ≤ Real.sin (11007/2048) ∧ Real.sin (11007/2048) ≤ (-7886889659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((199721973/200000000) ≤ Real.cos (27/512) ∧ Real.cos (27/512) ≤ (9986098651/10000000000)) ∧ ((527099367/10000000000) ≤ Real.sin (27/512) ∧ Real.sin (27/512) ≤ (65887421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((289768161/500000000) ≤ Real.cos (1951/2048) ∧ Real.cos (1951/2048) ≤ (5795363221/10000000000)) ∧ ((8149464101/10000000000) ≤ Real.sin (1951/2048) ∧ Real.sin (1951/2048) ≤ (4074732051/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-562773303/2500000000) ≤ Real.cos (1841/1024) ∧ Real.cos (1841/1024) ≤ (-2251093211/10000000000)) ∧ ((2435833781/2500000000) ≤ Real.sin (1841/1024) ∧ Real.sin (1841/1024) ≤ (77946681/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-8541583871/10000000000) ≤ Real.cos (2657/1024) ∧ Real.cos (2657/1024) ≤ (-854158387/1000000000)) ∧ ((5200129323/10000000000) ≤ Real.sin (2657/1024) ∧ Real.sin (2657/1024) ≤ (1300032331/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-305857467/312500000) ≤ Real.cos (6857/2048) ∧ Real.cos (6857/2048) ≤ (-9787438943/10000000000)) ∧ ((-2050862971/10000000000) ≤ Real.sin (6857/2048) ∧ Real.sin (6857/2048) ≤ (-205086297/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-1208640483/2000000000) ≤ Real.cos (4161/1024) ∧ Real.cos (4161/1024) ≤ (-3021601207/5000000000)) ∧ ((-995926897/1250000000) ≤ Real.sin (4161/1024) ∧ Real.sin (4161/1024) ≤ (-318696607/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (307721/2097152) ≤ (((20:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (41/64) 82 128 (307721/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((20:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (630017/4194304) :=
  rpow_hi 20 (by norm_num) (81/128) 81 128 (630017/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((78145677/2500000000) ≤ Real.cos (9715/2048) ∧ Real.cos (9715/2048) ≤ (312582709/10000000000)) ∧ ((-9995113409/10000000000) ≤ Real.sin (9715/2048) ∧ Real.sin (9715/2048) ≤ (-156173647/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (596503/4194304) ≤ (((21:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (41/64) 82 128 (596503/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((21:ℕ)):ℝ)^(-((81/128):ℝ)) ≤ (1221725/8388608) :=
  rpow_hi 21 (by norm_num) (81/128) 81 128 (1221725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (83/128) 83 128 (10703373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 82 128 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (83/128) 83 128 (8228799/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 82 128 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (83/128) 83 128 (6828439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 82 128 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (83/128) 83 128 (1477139/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 82 128 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (83/128) 83 128 (5249733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 82 128 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (83/128) 83 128 (4750359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 82 128 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (83/128) 83 128 (4356345/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 82 128 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (83/128) 83 128 (4036017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 82 128 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (83/128) 83 128 (1884743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 82 128 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (83/128) 83 128 (1771787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 82 128 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (83/128) 83 128 (418647/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 82 128 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (83/128) 83 128 (3179779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 82 128 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (83/128) 83 128 (1515295/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((14:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3093727/16777216) :=
  rpow_hi 14 (by norm_num) (41/64) 82 128 (3093727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (83/128) 83 128 (724499/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((15:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2959967/16777216) :=
  rpow_hi 15 (by norm_num) (41/64) 82 128 (2959967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (83/128) 83 128 (694805/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((16:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1420041/8388608) :=
  rpow_hi 16 (by norm_num) (41/64) 82 128 (1420041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (83/128) 83 128 (2672085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((17:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2731895/16777216) :=
  rpow_hi 17 (by norm_num) (41/64) 82 128 (2731895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 84 128 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((2:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5351689/8388608) :=
  rpow_hi 2 (by norm_num) (83/128) 83 128 (5351689/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 84 128 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((3:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2057201/4194304) :=
  rpow_hi 3 (by norm_num) (83/128) 83 128 (2057201/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 84 128 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((4:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1707111/4194304) :=
  rpow_hi 4 (by norm_num) (83/128) 83 128 (1707111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 84 128 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((5:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (5908561/16777216) :=
  rpow_hi 5 (by norm_num) (83/128) 83 128 (5908561/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 84 128 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((6:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2624869/8388608) :=
  rpow_hi 6 (by norm_num) (83/128) 83 128 (2624869/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 84 128 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((7:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1187591/4194304) :=
  rpow_hi 7 (by norm_num) (83/128) 83 128 (1187591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 84 128 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((8:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2178175/8388608) :=
  rpow_hi 8 (by norm_num) (83/128) 83 128 (2178175/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 84 128 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((9:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2018011/8388608) :=
  rpow_hi 9 (by norm_num) (83/128) 83 128 (2018011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 84 128 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((10:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3769491/16777216) :=
  rpow_hi 10 (by norm_num) (83/128) 83 128 (3769491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 84 128 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((11:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3543579/16777216) :=
  rpow_hi 11 (by norm_num) (83/128) 83 128 (3543579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 84 128 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((12:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3349181/16777216) :=
  rpow_hi 12 (by norm_num) (83/128) 83 128 (3349181/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 84 128 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((13:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (397473/2097152) :=
  rpow_hi 13 (by norm_num) (83/128) 83 128 (397473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (21/32) 84 128 (1484373/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((14:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (3030595/16777216) :=
  rpow_hi 14 (by norm_num) (83/128) 83 128 (3030595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (21/32) 84 128 (2837329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((15:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2898001/16777216) :=
  rpow_hi 15 (by norm_num) (83/128) 83 128 (2898001/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (21/32) 84 128 (2719667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((16:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (2779225/16777216) :=
  rpow_hi 16 (by norm_num) (83/128) 83 128 (2779225/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (83/128) 83 128 (2574861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((18:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1316835/8388608) :=
  rpow_hi 18 (by norm_num) (41/64) 82 128 (1316835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-((83/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (83/128) 83 128 (310769/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((19:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1272005/8388608) :=
  rpow_hi 19 (by norm_num) (41/64) 82 128 (1272005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (21/32) 84 128 (2613589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((17:ℕ)):ℝ)^(-((83/128):ℝ)) ≤ (1336045/8388608) :=
  rpow_hi 17 (by norm_num) (83/128) 83 128 (1336045/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((-1955666377/2000000000) ≤ Real.cos (3433/1024) ∧ Real.cos (3433/1024) ≤ (-2444582971/2500000000)) ∧ ((-523463559/2500000000) ≤ Real.sin (3433/1024) ∧ Real.sin (3433/1024) ≤ (-418770847/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 43 64 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 42 64 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((-1133046367/1250000000) ≤ Real.cos (5541/2048) ∧ Real.cos (5541/2048) ≤ (-1812874187/2000000000)) ∧ ((2111704261/5000000000) ≤ Real.sin (5541/2048) ∧ Real.sin (5541/2048) ≤ (4223408523/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 43 64 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 42 64 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 43 64 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 42 64 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((-2319946911/2500000000) ≤ Real.cos (451/128) ∧ Real.cos (451/128) ≤ (-9279787643/10000000000)) ∧ ((-3726330809/10000000000) ≤ Real.sin (451/128) ∧ Real.sin (451/128) ≤ (-465791351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 43 64 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 42 64 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((1949552583/2000000000) ≤ Real.cos (12407/2048) ∧ Real.cos (12407/2048) ≤ (2436940729/2500000000)) ∧ ((-3570947/16000000) ≤ Real.sin (12407/2048) ∧ Real.sin (12407/2048) ≤ (-1115920937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 43 64 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 42 64 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt234 : ((-424726377/1250000000) ≤ Real.cos (3927/2048) ∧ Real.cos (3927/2048) ≤ (-679562203/2000000000)) ∧ ((940504547/1000000000) ≤ Real.sin (3927/2048) ∧ Real.sin (3927/2048) ≤ (9405045471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 43 64 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 42 64 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((-2016626901/2500000000) ≤ Real.cos (7729/2048) ∧ Real.cos (7729/2048) ≤ (-8066507603/10000000000)) ∧ ((-5910283841/10000000000) ≤ Real.sin (7729/2048) ∧ Real.sin (7729/2048) ≤ (-18469637/31250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp238 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 43 64 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 42 64 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt240 : ((643256409/1000000000) ≤ Real.cos (5541/1024) ∧ Real.cos (5541/1024) ≤ (6432564091/10000000000)) ∧ ((-1914127073/2500000000) ≤ Real.sin (5541/1024) ∧ Real.sin (5541/1024) ≤ (-7656508291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 43 64 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 42 64 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt243 : ((8293944527/10000000000) ≤ Real.cos (607/1024) ∧ Real.cos (607/1024) ≤ (518371533/625000000)) ∧ ((2793317211/5000000000) ≤ Real.sin (607/1024) ∧ Real.sin (607/1024) ≤ (5586634423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 43 64 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 42 64 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 43 64 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 42 64 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((-9998928441/10000000000) ≤ Real.cos (1601/512) ∧ Real.cos (1601/512) ≤ (-249973211/250000000)) ∧ ((18298757/1250000000) ≤ Real.sin (1601/512) ∧ Real.sin (1601/512) ≤ (146390057/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 43 64 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 42 64 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt251 : ((-4552410149/10000000000) ≤ Real.cos (8683/2048) ∧ Real.cos (8683/2048) ≤ (-1138102537/2500000000)) ∧ ((-1112960311/1250000000) ≤ Real.sin (8683/2048) ∧ Real.sin (8683/2048) ≤ (-8903682487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (43/64) 43 64 (2994255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((13:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3116699/16777216) :=
  rpow_hi 13 (by norm_num) (21/32) 42 64 (3116699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((5291771807/10000000000) ≤ Real.cos (10793/2048) ∧ Real.cos (10793/2048) ≤ (165367869/312500000)) ∧ ((-4242556751/5000000000) ≤ Real.sin (10793/2048) ∧ Real.sin (10793/2048) ≤ (-8485113501/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (43/64) 43 64 (1424409/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((14:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2968751/16777216) :=
  rpow_hi 14 (by norm_num) (21/32) 42 64 (2968751/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((9985325469/10000000000) ≤ Real.cos (12757/2048) ∧ Real.cos (12757/2048) ≤ (998532547/1000000000)) ∧ ((-108309791/2000000000) ≤ Real.sin (12757/2048) ∧ Real.sin (12757/2048) ≤ (-270774477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (43/64) 43 64 (84993/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((15:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1418667/8388608) :=
  rpow_hi 15 (by norm_num) (21/32) 42 64 (1418667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((3326975201/5000000000) ≤ Real.cos (863/1024) ∧ Real.cos (863/1024) ≤ (6653950403/10000000000)) ∧ ((7464914201/10000000000) ≤ Real.sin (863/1024) ∧ Real.sin (863/1024) ≤ (3732457101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (43/64) 43 64 (1302181/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((16:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (339959/2097152) :=
  rpow_hi 16 (by norm_num) (21/32) 42 64 (339959/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((-143123601/1250000000) ≤ Real.cos (863/512) ∧ Real.cos (863/512) ≤ (-1144988807/10000000000)) ∧ ((9934233771/10000000000) ≤ Real.sin (863/512) ∧ Real.sin (863/512) ≤ (2483558443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (43/64) 43 64 (625103/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((17:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1306797/8388608) :=
  rpow_hi 17 (by norm_num) (21/32) 42 64 (1306797/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1580411409/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3137012037/5000000000) := imul_px (-1580411409/2500000000) (-3137012037/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1500943811/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-89705217/625000000) := imul_px (-1500943811/10000000000) (-89705217/625000000) hp2 hs2 (by norm_num)
  have hS2 : (919588591/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1862987963/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1500943811/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-89705217/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4635911157/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4566872261/10000000000) := imul_px (-4635911157/10000000000) (-4566872261/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (971089443/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2027470607/10000000000) := imul_nn (971089443/5000000000) (2027470607/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-957556793/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-168179267/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (17649403/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (118437427/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (464185509/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3788215471/10000000000) := imul_nn (464185509/1250000000) (3788215471/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1804712347/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (14794397/78125000) := imul_nn (1804712347/10000000000) (14794397/78125000) hp4 hs4 (by norm_num)
  have hS4 : (2755927279/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (92103723/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1122973711/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2485869951/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1674436493/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3275155673/10000000000) := imul_px (-1674436493/5000000000) (-3275155673/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1541184201/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-11341483/78125000) := imul_px (-1541184201/10000000000) (-11341483/78125000) hp5 hs5 (by norm_num)
  have hS5 : (-592945707/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-327836537/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (704763221/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1034160127/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3159896849/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (643709487/2000000000) := imul_nn (3159896849/10000000000) (643709487/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-616973013/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-532401853/10000000000) := imul_px (-616973013/10000000000) (-532401853/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1283475571/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1445355449/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (685861/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (250879137/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-147994377/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-548055179/5000000000) := imul_px (-147994377/1250000000) (-548055179/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2675839353/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (549378207/2000000000) := imul_nn (2675839353/10000000000) (549378207/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (691498063/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (89730027/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2763629561/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3248649309/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1065789843/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2050212433/10000000000) := imul_px (-1065789843/5000000000) (-2050212433/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-439526179/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-836268737/5000000000) := imul_px (-439526179/2500000000) (-836268737/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-18714589/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-255611893/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (201104969/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (315222367/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (420702857/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (17660609/100000000) := imul_nn (420702857/2500000000) (17660609/100000000) hp9 hc9 (by norm_num)
  have hi9 : (-1866809093/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-892388691/5000000000) := imul_px (-1866809093/10000000000) (-892388691/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (233556967/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1510449007/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-107660531/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-208665547/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (913867831/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (952471767/5000000000) := imul_nn (913867831/5000000000) (952471767/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1387414029/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (367500511/2500000000) := imul_nn (1387414029/10000000000) (367500511/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (276196353/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3415392541/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (526129781/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1261336497/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-923765119/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-168406551/2000000000) := imul_px (-923765119/10000000000) (-168406551/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (998309997/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1031603793/5000000000) := imul_nn (998309997/5000000000) (1031603793/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1838198411/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1286679893/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (100909991/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3324544083/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-105751791/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2070587767/10000000000) := imul_px (-105751791/500000000) (-2070587767/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-142486013/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-35478929/5000000000) := imul_px (-142486013/10000000000) (-35478929/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-276837409/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (502772019/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1190131881/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (130143449/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-824356847/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-149139019/2000000000) := imul_px (-824356847/10000000000) (-149139019/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-186367873/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1799790717/10000000000) := imul_px (-186367873/1000000000) (-1799790717/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-68824641/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-60730769/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (64573129/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (363448877/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (4208777/39062500) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (577370353/5000000000) := imul_nn (4208777/39062500) (577370353/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1575963649/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-300952973/2000000000) := imul_px (-1575963649/10000000000) (-300952973/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1484209/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (91181763/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1059378617/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-50969357/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (900444667/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (920414329/5000000000) := imul_nn (900444667/5000000000) (920414329/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-322033/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (32288197/5000000000) := imul_px (-322033/2000000000) (32288197/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (177714199/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (172040393/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-530494391/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (13607037/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (3952325223551469271/102400000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (941261/1048576) (979763/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (469/512) (19251/1048576) (by norm_num) hx16
  have hc16r : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15588687/25000000) := cos_encl2 _ (469/512) (isub (5943205171/10000000000) (15588687/25000000) (imul_nn (761103353/1250000000) (6089853147/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-145621653/10000000000) (145621653/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8043619703/10000000000) := sin_encl2 _ (469/512) (iadd (195466837/250000000) (8043619703/10000000000) (imul_nn (7930478217/10000000000) (3965907483/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-111804737/10000000000) (111804737/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (15588687/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8043619703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1028106703/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1102287447/10000000000) := imul_nn (1028106703/10000000000) (1102287447/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (84533833/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (355481391/2500000000) := imul_nn (84533833/625000000) (355481391/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2805248693/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (770986747/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (145776273/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1435532601/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (2019372810975397969/51200000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (912987/524288) (932773/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3605/2048) (9893/524288) (by norm_num) hx17
  have hc17r : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-424402299/2500000000) := cos_encl2 _ (3605/2048) (isub (-2068579691/10000000000) (-424402299/2500000000) (imul_py (-2942597/15625000) (-1882926807/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185317611/10000000000) (185317611/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4928300671/5000000000) := sin_encl2 _ (3605/2048) (iadd (1222972609/1250000000) (4928300671/5000000000) (imul_nn (4909658449/5000000000) (2455266329/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-17768013/5000000000) (17768013/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-424402299/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4928300671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-88020157/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-141307071/5000000000) := imul_px (-88020157/2500000000) (-141307071/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (814390863/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1677633403/10000000000) := imul_nn (814390863/5000000000) (1677633403/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (490633613/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3572319593/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (30005223/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (778291501/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (673453/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2755339/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (1030056235219910453/25600000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2660715/1048576) (2700949/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1309/512) (20117/1048576) (by norm_num) hx18
  have hc18r : (-8443317893/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2057479811/2500000000) := cos_encl2 _ (1309/512) (isub (-8443317893/10000000000) (-2057479811/2500000000) (imul_py (-2084346437/2500000000) (-8335851389/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-21186429/2000000000) (21186429/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5360624417/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1420386793/2500000000) := sin_encl2 _ (1309/512) (iadd (5360624417/10000000000) (1420386793/2500000000) (imul_nn (1104115543/2000000000) (2760796937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-79976649/5000000000) (79976649/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8443317893/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2057479811/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5360624417/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1420386793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1386654561/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-264285269/2000000000) := imul_px (-1386654561/10000000000) (-264285269/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (86072173/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (933086187/10000000000) := imul_nn (86072173/1000000000) (933086187/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (33328547/312500000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (35170207/156250000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1390528001/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4046252191/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (650801/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1331893/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (8394595529600837649/204800000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (862485/262144) (872683/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3389/1024) (5099/262144) (by norm_num) hx19
  have hc19r : (-989176909/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912431857/5000000000) := cos_encl2 _ (3389/1024) (isub (-989176909/1000000000) (-4912431857/5000000000) (imul_py (-9859248957/10000000000) (-9857383847/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-32520133/10000000000) (32520133/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-372732361/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-295959647/2000000000) := sin_encl2 _ (3389/1024) (iadd (-372732361/2000000000) (-295959647/2000000000) (imul_py (-1671888159/10000000000) (-1671571881/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-95886823/5000000000) (95886823/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-989176909/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4912431857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-372732361/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-295959647/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1570555927/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-190556977/1250000000) := imul_px (-1570555927/10000000000) (-190556977/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-147950537/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-229610007/10000000000) := imul_px (-147950537/5000000000) (-229610007/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-504042423/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (90804679/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (155322183/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (477080273/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (2520063/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (80617/524288) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (8540832711899742699/204800000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4240109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8241/2048) (20717/1048576) (by norm_num) hx20
  have hc20r : (-6506082051/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549925373/2500000000) := cos_encl2 _ (8241/2048) (isub (-6506082051/10000000000) (-1549925373/2500000000) (imul_py (-1270702359/2000000000) (-1588067937/2500000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-9535641/625000000) (9535641/625000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3923880701/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595198107/10000000000) := sin_encl2 _ (8241/2048) (iadd (-3923880701/5000000000) (-7595198107/10000000000) (imul_py (-1930558337/2500000000) (-7720726161/10000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-62764027/5000000000) (62764027/5000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6506082051/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1549925373/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3923880701/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595198107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-250101479/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-931241413/10000000000) := imul_px (-250101479/2500000000) (-931241413/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-150838609/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-228171083/2000000000) := imul_px (-150838609/1250000000) (-228171083/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1504448339/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-204803981/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (159805757/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2675786769/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2443445/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (2502265/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (8679933469946793331/204800000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4910871/1048576) (4953321/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9633/2048) (21225/1048576) (by norm_num) hx21
  have hc21r : (-58033089/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (22934339/2000000000) := cos_encl2 _ (9633/2048) (isub (-58033089/2000000000) (22934339/2000000000) (imul_py (-17551173/2000000000) (-17547577/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10120479/500000000) (10120479/500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1000139127/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2498947511/2500000000) := sin_encl2 _ (9633/2048) (iadd (-1000139127/1000000000) (-2498947511/2500000000) (imul_py (-4999807469/5000000000) (-1249695797/1250000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-444083/2500000000) (444083/2500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-58033089/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (22934339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1000139127/1000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2498947511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-8655439/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (1068931/625000000) := imul_px (-8655439/2000000000) (1068931/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-372918417/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1455793571/10000000000) := imul_px (-372918417/2500000000) (-1455793571/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-773862767/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-37540217/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-53306903/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (609996599/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (17230373/2500000000) (145099269/2500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2971131037/10000000000) (16999485299/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-181764219/2000000000) (22447551/625000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-47637883/125000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (17939043191/10000000000) := iadd (-47637883/125000000) (17939043191/10000000000) (iadd (-580441909/2000000000) (140639059/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21566134553/10000000000) (-130648387/500000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-9149949/200000000) (15992071/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-7831286757/2500000000) (-30571664991/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (8925570083/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (14584838369/5000000000) := isub (8925570083/10000000000) (14584838369/5000000000) (isub (-5411523727/2500000000) (-215547029/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3206793/5000000000) (16228949/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-10392551627/5000000000) (-20265954447/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-519787921/250000000) (-10124862749/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-301513993/5000000000) (59578289/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (534549201/10000000000) (279688813/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-290601403/2500000000) (-59247209/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-485989866853/2500000000) (-970104527473/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34802246093/10000000000) (9253101349/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-166236683/500000000) (1682582259/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1380260763/2500000000) (-5066488611/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-1105722089/1250000000) (836605671/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-160179309/10000000000) (63301933/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (141227193429/5000000000) (7249382873/250000000) hw hi21 (by norm_num)
  have hZI := isub (-290135494229/10000000000) (-11295643397/400000000) g3 g4 (by norm_num)
  have hPR2 : (313936491/500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (28348081067/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3961178389/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (28630280001/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (313936491/500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3961178389/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (5/8) (81/128) (28537/2048) (2502265/16777216) (313936491/500000000) (3961178389/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-785938149/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-624014063/1000000000) := imul_px (-785938149/1250000000) (-624014063/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1492837869/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-356883023/2500000000) := imul_px (-1492837869/10000000000) (-356883023/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (464061851/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (375985937/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1492837869/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-356883023/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2298145947/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-905568633/2000000000) := imul_px (-2298145947/5000000000) (-905568633/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (60174399/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (502535877/2500000000) := imul_nn (60174399/312500000) (502535877/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-441898543/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-153596759/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (432742899/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (72826427/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3673482217/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3747408911/10000000000) := imul_nn (3673482217/10000000000) (3747408911/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (892635943/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1873284113/10000000000) := imul_nn (892635943/5000000000) (1873284113/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2789685131/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (744856279/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (443602957/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2455895529/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3307028557/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3234232883/10000000000) := imul_px (-3307028557/10000000000) (-3234232883/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-190240873/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-716785417/5000000000) := imul_px (-190240873/1250000000) (-716785417/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-258671713/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-254807767/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (696087801/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (204464939/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3115971991/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1586903931/5000000000) := imul_nn (3115971991/10000000000) (1586903931/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2433587/40000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-525001081/10000000000) := imul_px (-2433587/40000000) (-525001081/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (519725713/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (583800019/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (87691051/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (248661807/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-583046109/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-215914543/2000000000) := imul_px (-583046109/5000000000) (-215914543/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2635467437/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2705447603/10000000000) := imul_nn (2635467437/10000000000) (2705447603/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1432536347/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (91971369/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (340394811/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3202771217/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-524307759/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2017174141/10000000000) := imul_px (-524307759/2500000000) (-2017174141/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1729774307/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1645585251/10000000000) := imul_px (-1729774307/10000000000) (-1645585251/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-664694689/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-177746761/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (993384181/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (778592983/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (413542827/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (347200699/2000000000) := imul_nn (413542827/2500000000) (347200699/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1835037009/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-877200941/5000000000) := imul_px (-1835037009/10000000000) (-877200941/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (989476619/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (779128367/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-210413207/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-49303979/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (897575211/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (467745529/2500000000) := imul_nn (897575211/5000000000) (467745529/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (340669733/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (721897391/5000000000) := imul_nn (340669733/2500000000) (721897391/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2784627041/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (68584777/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (65128263/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (623289433/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-906620757/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-41320273/500000000) := imul_px (-906620757/10000000000) (-41320273/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1959564703/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2024916059/10000000000) := imul_nn (1959564703/10000000000) (2024916059/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (469501571/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (260283339/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2480590807/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (130859797/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-259296507/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2030778367/10000000000) := imul_px (-259296507/1250000000) (-2030778367/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-139746571/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-17398403/2500000000) := imul_px (-139746571/10000000000) (-17398403/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-49091443/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (572055023/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (585211059/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3201901313/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-808002279/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-73090107/1000000000) := imul_px (-808002279/10000000000) (-73090107/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-913352431/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-352816847/2000000000) := imul_px (-913352431/5000000000) (-352816847/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1004368051/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-158846047/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (257069687/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (718908539/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (263865013/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (565588213/5000000000) := imul_nn (263865013/2500000000) (565588213/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-77190183/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-368514491/2500000000) := imul_px (-77190183/500000000) (-368514491/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (51092001/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (972330379/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-514832143/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-18120443/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (220398597/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1802292213/10000000000) := imul_nn (220398597/1250000000) (1802292213/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-788229/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (63224533/10000000000) := imul_px (-788229/5000000000) (63224533/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1814280777/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (21676739/78125000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-128905093/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (26983647/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (3952325223551469271/102400000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (941261/1048576) (979763/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (469/512) (19251/1048576) (by norm_num) hx16
  have hc16r : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15588687/25000000) := cos_encl2 _ (469/512) (isub (5943205171/10000000000) (15588687/25000000) (imul_nn (761103353/1250000000) (6089853147/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-145621653/10000000000) (145621653/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8043619703/10000000000) := sin_encl2 _ (469/512) (iadd (195466837/250000000) (8043619703/10000000000) (imul_nn (7930478217/10000000000) (3965907483/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-111804737/10000000000) (111804737/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (15588687/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8043619703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (503038177/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (8629343/80000000) := imul_nn (503038177/5000000000) (8629343/80000000) hp16 hc16 (by norm_num)
  have hi16 : (1323558969/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1391456857/10000000000) := imul_nn (1323558969/10000000000) (1391456857/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2820357131/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3853290467/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11692729/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (177305063/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (2019372810975397969/51200000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (912987/524288) (932773/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3605/2048) (9893/524288) (by norm_num) hx17
  have hc17r : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-424402299/2500000000) := cos_encl2 _ (3605/2048) (isub (-2068579691/10000000000) (-424402299/2500000000) (imul_py (-2942597/15625000) (-1882926807/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185317611/10000000000) (185317611/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4928300671/5000000000) := sin_encl2 _ (3605/2048) (iadd (1222972609/1250000000) (4928300671/5000000000) (imul_nn (4909658449/5000000000) (2455266329/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-17768013/5000000000) (17768013/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-424402299/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4928300671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-344373089/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-276427363/10000000000) := imul_px (-344373089/10000000000) (-276427363/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (99570353/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (410226913/2500000000) := imul_nn (99570353/625000000) (410226913/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1237992021/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (27944243/78125000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1885443873/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (764837039/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (1030056235219910453/25600000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2660715/1048576) (2700949/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1309/512) (20117/1048576) (by norm_num) hx18
  have hc18r : (-8443317893/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2057479811/2500000000) := cos_encl2 _ (1309/512) (isub (-8443317893/10000000000) (-2057479811/2500000000) (imul_py (-2084346437/2500000000) (-8335851389/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-21186429/2000000000) (21186429/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5360624417/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1420386793/2500000000) := sin_encl2 _ (1309/512) (iadd (5360624417/10000000000) (1420386793/2500000000) (imul_nn (1104115543/2000000000) (2760796937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-79976649/5000000000) (79976649/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8443317893/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2057479811/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5360624417/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1420386793/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-67784647/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-5167687/40000000) := imul_px (-67784647/500000000) (-5167687/40000000) hp18 hc18 (by norm_num)
  have hi18 : (420751837/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (912251971/10000000000) := imul_nn (420751837/5000000000) (912251971/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (560145551/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1142470677/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2726947547/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3971600127/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (8394595529600837649/204800000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (862485/262144) (872683/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3389/1024) (5099/262144) (by norm_num) hx19
  have hc19r : (-989176909/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912431857/5000000000) := cos_encl2 _ (3389/1024) (isub (-989176909/1000000000) (-4912431857/5000000000) (imul_py (-9859248957/10000000000) (-9857383847/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-32520133/10000000000) (32520133/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-372732361/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-295959647/2000000000) := sin_encl2 _ (3389/1024) (iadd (-372732361/2000000000) (-295959647/2000000000) (imul_py (-1671888159/10000000000) (-1671571881/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-95886823/5000000000) (95886823/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-989176909/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4912431857/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-372732361/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-295959647/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1534840007/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1489788437/10000000000) := imul_px (-1534840007/10000000000) (-1489788437/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-57834401/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-112194243/5000000000) := imul_px (-57834401/2000000000) (-112194243/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-82909781/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (795152917/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1218887771/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3747211641/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-72992553/2500000000) (152217177/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (33936025733/10000000000) (10442790879/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-29161960133/10000000000) (-28305980303/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1120523847/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (24060191269/10000000000) := iadd (1120523847/2500000000) (24060191269/10000000000) (iadd (33644055521/10000000000) (13091542893/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5776358449/10000000000) (11079725973/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-55037171/400000000) (-175215117/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1098853619/2000000000) (-2131690617/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-63690163/1000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (17949923343/10000000000) := isub (-63690163/1000000000) (17949923343/10000000000) (isub (-306267679/625000000) (778478453/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (535392719/10000000000) (281787033/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-4029346439/10000000000) (-780922331/2500000000) hT hi19 (by norm_num)
  have hY := iadd (-87348843/250000000) (-1280057629/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21386586563/10000000000) (-5184798381/2500000000) hT hr19 (by norm_num)
  have v2 := imul_nx (20159903/2500000000) (53090173/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-21492766909/10000000000) (-1301239571/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1943938715459/10000000000) (-121261768937/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (18488693237/5000000000) (39189605713/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (14452350497/500000000) (59672698233/2000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-566626843/5000000000) (-103716247/1250000000) hwi hi19 (by norm_num)
  have hZ := iadd (143956878127/5000000000) (297533761189/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6014977471/10000000000) (-5508848279/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (21767795793/5000000000) (11242653119/2000000000) hw hi19 (by norm_num)
  have hZI := isub (-31114121533/5000000000) (-9808887973/2000000000) g3 g4 (by norm_num)
  have hPR2 : (7024932649/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (13556070383/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9500084047/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (14240599803/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7024932649/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9500084047/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (81/128) (41/64) (28537/2048) (2603209/16777216) (7024932649/10000000000) (9500084047/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (57101/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (57101/4096) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19789698578602091117/2048000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (19789698578602091117/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1769539/524288) (1771965/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6917/2048) (1213/524288) (by norm_num) hx2
  have hc2r : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4858865721/5000000000) := cos_encl2 _ (6917/2048) (isub (-9728569833/10000000000) (-4858865721/5000000000) (imul_py (-194463273/200000000) (-77785101/80000000) pt96.1 hd2.1 (by norm_num)) (imul_nx (-5406183/10000000000) (5406183/10000000000) pt96.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-462836271/2000000000) := sin_encl2 _ (6917/2048) (iadd (-294897363/1250000000) (-462836271/2000000000) (imul_py (-2336683257/10000000000) (-1168338501/5000000000) pt96.2 hd2.1 (by norm_num)) (imul_nx (-22495647/10000000000) (22495647/10000000000) pt96.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9728569833/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4858865721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-294897363/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-462836271/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6308198441/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6267137847/10000000000) := imul_px (-6308198441/10000000000) (-6267137847/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1529738589/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-373114179/2500000000) := imul_px (-1529738589/10000000000) (-373114179/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3691801559/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3732862153/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1529738589/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-373114179/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62731860295288511899/4096000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (62731860295288511899/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437483/524288) (1441493/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5623/2048) (2005/524288) (by norm_num) hx3
  have hc3r : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302836027/2500000000) := cos_encl2 _ (5623/2048) (isub (-9240913183/10000000000) (-2302836027/2500000000) (imul_py (-9226162379/10000000000) (-144157733/156250000) pt97.1 hd3.1 (by norm_num)) (imul_px (-3687701/2500000000) (3687701/2500000000) pt97.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946237349/5000000000) := sin_encl2 _ (5623/2048) (iadd (3821880483/10000000000) (1946237349/5000000000) (imul_nn (3857163487/10000000000) (1928595847/5000000000) pt97.2 hd3.1 (by norm_num)) (imul_nx (-8820751/2500000000) (8820751/2500000000) pt97.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9240913183/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302836027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3821880483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1946237349/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-581331991/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-919230783/2000000000) := imul_px (-581331991/1250000000) (-919230783/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1906991069/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (195895797/1000000000) := imul_nn (1906991069/10000000000) (195895797/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-958854369/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-431645881/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (589457/15625000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (233250627/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3957939715717882939/204800000000000000) := imul_nn (19780341091625852223/1024000000000000000) (3957939715717882939/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (61215/131072) (62433/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (483/1024) (609/131072) (by norm_num) hx4
  have hc4r : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (558073453/625000000) := cos_encl2 _ (483/1024) (isub (4443427533/5000000000) (558073453/625000000) (imul_nn (8907967079/10000000000) (1781612647/2000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-21112013/10000000000) (21112013/10000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2292610783/5000000000) := sin_encl2 _ (483/1024) (iadd (2251196713/5000000000) (2292610783/5000000000) (imul_nn (1135945743/2500000000) (227191601/500000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-20694773/5000000000) (20694773/5000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4443427533/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (558073453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251196713/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2292610783/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (924052981/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (750851423/2000000000) := imul_nn (924052981/2500000000) (750851423/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1872630997/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1927848901/10000000000) := imul_nn (1872630997/10000000000) (1927848901/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (547471511/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2890965353/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2249883477/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (478870031/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9190051423795036399/409600000000000000) := imul_nn (45928529707105286679/2048000000000000000) (9190051423795036399/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3750213/1048576) (3761851/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (917/256) (5819/1048576) (by norm_num) hx5
  have hc5r : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255462271/2500000000) := cos_encl2 _ (917/256) (isub (-9069306843/10000000000) (-2255462271/2500000000) (imul_py (-9045647607/10000000000) (-56534427/62500000) pt99.1 hd5.1 (by norm_num)) (imul_nx (-5914809/2500000000) (5914809/2500000000) pt99.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842619721/2000000000) := sin_encl2 _ (917/256) (iadd (-2156780323/5000000000) (-842619721/2000000000) (imul_py (-85267249/200000000) (-4263296801/10000000000) pt99.2 hd5.1 (by norm_num)) (imul_nx (-12549549/2500000000) (12549549/2500000000) pt99.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9069306843/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2255462271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2156780323/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-842619721/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-663358089/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-651641001/2000000000) := imul_px (-663358089/2000000000) (-651641001/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-788769031/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1521543847/10000000000) := imul_px (-788769031/5000000000) (-1521543847/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-57943289/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-91809913/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (134469083/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (218201577/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20462251490488397689/819200000000000000) := imul_nn (51131439973334351977/2048000000000000000) (20462251490488397689/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6426857/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3135/512) (6377/1048576) (by norm_num) hx6
  have hc6r : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988174957/1000000000) := cos_encl2 _ (3135/512) (isub (39448689/40000000) (988174957/1000000000) (imul_nn (2467967407/2500000000) (308501631/312500000) pt100.1 hd6.1 (by norm_num)) (imul_nx (-4848689/5000000000) (4848689/5000000000) pt100.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383620379/2500000000) := sin_encl2 _ (3135/512) (iadd (-1654586379/10000000000) (-383620379/2500000000) (imul_py (-398637173/2500000000) (-1594519203/10000000000) pt100.2 hd6.1 (by norm_num)) (imul_px (-60037687/10000000000) (60037687/10000000000) pt100.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (39448689/40000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (988174957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1654586379/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-383620379/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3173573487/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (644940277/2000000000) := imul_nn (3173573487/10000000000) (644940277/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-539939507/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-493784709/10000000000) := imul_px (-539939507/10000000000) (-493784709/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2594140597/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2857461733/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (33101477/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (379021599/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27778353855314576151/1024000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (27778353855314576151/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (261467/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (509/256) (859/131072) (by norm_num) hx7
  have hc7r : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997316011/5000000000) := cos_encl2 _ (509/256) (isub (-822906889/2000000000) (-1997316011/5000000000) (imul_py (-4054626771/10000000000) (-253408731/625000000) pt101.1 hd7.1 (by norm_num)) (imul_px (-29953837/5000000000) (29953837/5000000000) pt101.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9167688607/10000000000) := sin_encl2 _ (509/256) (iadd (9114347089/10000000000) (9167688607/10000000000) (imul_nn (4570459847/5000000000) (4570558001/5000000000) pt101.2 hd7.1 (by norm_num)) (imul_nx (-5314521/2000000000) (5314521/2000000000) pt101.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-822906889/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1997316011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9114347089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9167688607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1219367553/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-582985787/5000000000) := imul_px (-1219367553/10000000000) (-582985787/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (665084391/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2716900823/10000000000) := imul_nn (665084391/2500000000) (2716900823/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (343693261/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1691490159/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (174546467/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1547961211/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118738191471511192427/4096000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (118738191471511192427/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2014399/524288) (2021697/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7883/2048) (3649/524288) (by norm_num) hx8
  have hc8r : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-472142843/625000000) := cos_encl2 _ (7883/2048) (isub (-764494253/1000000000) (-472142843/625000000) (imul_py (-7599706043/10000000000) (-303980879/400000000) pt102.1 hd8.1 (by norm_num)) (imul_nx (-45236487/10000000000) (45236487/10000000000) pt102.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161163093/250000000) := sin_encl2 _ (7883/2048) (iadd (-6552467763/10000000000) (-161163093/250000000) (imul_py (-6499574453/10000000000) (-649941703/1000000000) pt102.2 hd8.1 (by norm_num)) (imul_nx (-5289331/1000000000) (5289331/1000000000) pt102.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-764494253/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-472142843/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6552467763/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-161163093/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2084218173/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2026313171/10000000000) := imul_px (-2084218173/10000000000) (-2026313171/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-893189997/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1729174247/10000000000) := imul_px (-893189997/5000000000) (-1729174247/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-709445129/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-83705753/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (503181739/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (54669927/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125463720590526375211/4096000000000000000) := imul_nn (15675549440854249877/512000000000000000) (125463720590526375211/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5749751/1048576) (5765129/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11245/2048) (7689/1048576) (by norm_num) hx9
  have hc9r : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7073154051/10000000000) := cos_encl2 _ (11245/2048) (isub (696853381/1000000000) (7073154051/10000000000) (imul_nn (7020749551/10000000000) (702093831/1000000000) pt103.1 hd9.1 (by norm_num)) (imul_nx (-52215741/10000000000) (52215741/10000000000) pt103.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282766793/400000000) := sin_encl2 _ (11245/2048) (iadd (-717232757/1000000000) (-282766793/400000000) (imul_py (-356042221/500000000) (-284826119/400000000) pt103.2 hd9.1 (by norm_num)) (imul_px (-1029663/200000000) (1029663/200000000) pt103.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (696853381/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7073154051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-717232757/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-282766793/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (17349403/100000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (447869873/2500000000) := imul_nn (17349403/100000000) (447869873/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-363319607/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-54999857/312500000) := imul_px (-363319607/2000000000) (-54999857/312500000) hp9 hs9 (by norm_num)
  have hS9 : (1025495171/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9104103/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-810234557/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-393247249/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65739955697551977369/2048000000000000000) := imul_nn (6570887079874438007/204800000000000000) (65739955697551977369/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (700951/1048576) (717289/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1385/2048) (8169/1048576) (by norm_num) hx10
  have hc10r : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7847890167/10000000000) := cos_encl2 _ (1385/2048) (isub (1937533267/2500000000) (7847890167/10000000000) (imul_nn (7798893279/10000000000) (1949782489/2500000000) pt104.1 hd10.1 (by norm_num)) (imul_px (-48760211/10000000000) (48760211/10000000000) pt104.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6319639081/10000000000) := sin_encl2 _ (1385/2048) (iadd (6197929879/10000000000) (6319639081/10000000000) (imul_nn (782336189/1250000000) (782359931/1250000000) pt104.2 hd10.1 (by norm_num)) (imul_px (-60759633/10000000000) (60759633/10000000000) pt104.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1937533267/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7847890167/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6197929879/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6319639081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (902539811/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1861029027/10000000000) := imul_nn (902539811/5000000000) (1861029027/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (90222297/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1498623391/10000000000) := imul_nn (90222297/625000000) (1498623391/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2830574793/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3317685507/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (126664439/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (552688071/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136922217972110716563/4096000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (136922217972110716563/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093411/1048576) (2110109/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4105/2048) (8349/1048576) (by norm_num) hx11
  have hc11r : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206450011/500000000) := cos_encl2 _ (4105/2048) (isub (-4273641429/10000000000) (-206450011/500000000) (imul_py (-2100693707/5000000000) (-840250847/2000000000) pt105.1 hd11.1 (by norm_num)) (imul_px (-14450803/2000000000) (14450803/2000000000) pt105.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1138506403/1250000000) := sin_encl2 _ (4105/2048) (iadd (9040858771/10000000000) (1138506403/1250000000) (imul_nn (9074311171/10000000000) (1134324853/1250000000) pt105.2 hd11.1 (by norm_num)) (imul_nx (-83631/25000000) (83631/25000000) pt105.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4273641429/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-206450011/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9040858771/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1138506403/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-477417069/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-905395373/10000000000) := imul_px (-477417069/5000000000) (-905395373/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (396490737/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (508739349/2500000000) := imul_nn (396490737/2000000000) (508739349/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (375148131/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1206145067/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (65394397/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1570166769/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141890654609595579193/4096000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (141890654609595579193/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3382295/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6589/2048) (8727/1048576) (by norm_num) hx12
  have hc12r : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9964727893/10000000000) := cos_encl2 _ (6589/2048) (isub (-9977660559/10000000000) (-9964727893/10000000000) (imul_py (-99713669/100000000) (-623188847/625000000) pt106.1 hd12.1 (by norm_num)) (imul_nx (-6293659/10000000000) (6293659/10000000000) pt106.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-673187407/10000000000) := sin_encl2 _ (6589/2048) (iadd (-167838261/2000000000) (-673187407/10000000000) (imul_py (-189050613/2500000000) (-37808813/500000000) pt106.2 hd12.1 (by norm_num)) (imul_nx (-82988853/10000000000) (82988853/10000000000) pt106.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9977660559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9964727893/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-167838261/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-673187407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2111255189/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-82719089/400000000) := imul_px (-2111255189/10000000000) (-82719089/400000000) hp12 hc12 (by norm_num)
  have hi12 : (-35514277/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-34926599/2500000000) := imul_px (-35514277/2000000000) (-34926599/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-117757267/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (344312909/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (487640899/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1500313571/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14646117326046221543/409600000000000000) := imul_nn (73195959813853113663/2048000000000000000) (14646117326046221543/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4533871/1048576) (4552081/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8873/2048) (9105/1048576) (by norm_num) hx13
  have hc13r : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3627210439/10000000000) := cos_encl2 _ (8873/2048) (isub (-1894317169/5000000000) (-3627210439/10000000000) (imul_py (-3707992283/10000000000) (-1853926247/5000000000) pt107.1 hd13.1 (by norm_num)) (imul_nx (-16128411/2000000000) (16128411/2000000000) pt107.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156822893/1250000000) := sin_encl2 _ (8873/2048) (iadd (-9319327773/10000000000) (-1156822893/1250000000) (imul_py (-9287130517/10000000000) (-23216951/25000000) pt107.2 hd13.1 (by norm_num)) (imul_nx (-4024657/1250000000) (4024657/1250000000) pt107.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1894317169/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3627210439/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9319327773/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1156822893/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-762550117/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-715574957/10000000000) := imul_px (-762550117/10000000000) (-715574957/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1875729839/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1825741309/10000000000) := imul_px (-1875729839/10000000000) (-1825741309/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-998064651/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-11601939/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17577333/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1174885833/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18836601572301486919/512000000000000000) := imul_nn (941384737690048123/25600000000000000) (18836601572301486919/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (704451/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10989/2048) (1155/131072) (by norm_num) hx14
  have hc14r : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (768542697/1250000000) := cos_encl2 _ (10989/2048) (isub (46938757/78125000) (768542697/1250000000) (imul_nn (3039066619/5000000000) (3039184617/5000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-34986171/5000000000) (34986171/5000000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3943374123/5000000000) := sin_encl2 _ (10989/2048) (iadd (-1998545281/2500000000) (-3943374123/5000000000) (imul_py (-3970309417/5000000000) (-992538817/1250000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-5356229/1000000000) (5356229/1000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (46938757/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (768542697/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1998545281/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3943374123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1130985467/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1181485171/10000000000) := imul_nn (1130985467/10000000000) (1181485171/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-768093829/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-742306823/5000000000) := imul_px (-768093829/5000000000) (-742306823/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (8307551/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (810223123/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-486856501/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-309727813/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (604032713020266959/16000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (604032713020266959/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36647/1048576) (55513/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (45/1024) (9433/1048576) (by norm_num) hx15
  have hc15r : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1998859531/2000000000) := cos_encl2 _ (45/1024) (isub (9985989297/10000000000) (1998859531/2000000000) (imul_nn (199798827/200000000) (4995172801/5000000000) pt109.1 hd15.1 (by norm_num)) (imul_px (-3952053/10000000000) (3952053/10000000000) pt109.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (529184943/10000000000) := sin_encl2 _ (45/1024) (iadd (349420669/10000000000) (529184943/10000000000) (imul_nn (439293917/10000000000) (87862339/2000000000) pt109.2 hd15.1 (by norm_num)) (imul_px (-2808539/312500000) (2808539/312500000) pt109.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985989297/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1998859531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (349420669/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (529184943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (56233559/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (459870573/2500000000) := imul_nn (56233559/312500000) (459870573/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (15741389/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (97398173/10000000000) := imul_nn (15741389/2500000000) (97398173/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (120774669/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (529941083/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-455373723/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-5308241/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39579397157166210069/1024000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (39579397157166210069/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (61215/65536) (62433/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (483/512) (609/65536) (by norm_num) hx16
  have hc16r : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2972972487/5000000000) := cos_encl2 _ (483/512) (isub (5795237783/10000000000) (2972972487/5000000000) (imul_nn (9172601/15625000) (5870718117/10000000000) pt110.1 hd16.1 (by norm_num)) (imul_px (-75226857/10000000000) (75226857/10000000000) pt110.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4074951421/5000000000) := sin_encl2 _ (483/512) (iadd (2010111203/2500000000) (4074951421/5000000000) (imul_nn (8094999063/10000000000) (8095348591/10000000000) pt110.2 hd16.1 (by norm_num)) (imul_px (-54554251/10000000000) (54554251/10000000000) pt110.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5795237783/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2972972487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010111203/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4074951421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1002510033/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1051105283/10000000000) := imul_nn (1002510033/10000000000) (1051105283/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1390905239/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (36017849/250000000) := imul_nn (1390905239/10000000000) (36017849/250000000) hp16 hs16 (by norm_num)
  have hS16 : (2934904737/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1850405349/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (480157793/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3838701/31250000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-346951003/2500000000) (-1077660333/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (267622323/400000000) (17124505141/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (1002510033/625000000) (1051105283/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (21342914591/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4108066167/1250000000) := iadd (21342914591/10000000000) (4108066167/1250000000) (iadd (5302754063/10000000000) (2005855601/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40895203359/10000000000) (51591794841/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-11516103/250000000) (-176307939/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (1390905239/625000000) (36017849/15625000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (9010043969/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (29797955137/10000000000) := isub (9010043969/5000000000) (29797955137/10000000000) (isub (20535755649/5000000000) (52052438961/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-197082241/5000000000) (-11503411/312500000) hM hr16 (by norm_num)
  have u2 := imul_nn (19380987697/10000000000) (5021130849/2500000000) hT hi16 (by norm_num)
  have hY := iadd (3797364643/2000000000) (4929103561/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3492264259/2500000000) (1465311591/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-108053547/2000000000) (-510723017/10000000000) hM hi16 (by norm_num)
  have hYI := isub (14479780053/10000000000) (3038676729/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1945796914697/10000000000) (-1943881342411/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17417602539/5000000000) (4628739357/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-204523741669/10000000000) (-24359506859/1250000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1211311731/2500000000) (666868941/1250000000) hwi hi16 (by norm_num)
  have hZ := iadd (-39935698949/2000000000) (-11846318959/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3492264259/10000000000) (1946116957/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-280333677833/10000000000) (-54075094863/2000000000) hw hi16 (by norm_num)
  have hZI := isub (136933869287/5000000000) (284225911747/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2611178827/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (22383924483/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5924895293/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12019204201/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2611178827/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5924895293/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (5/8) (81/128) (57101/4096) (2965823/16777216) (2611178827/2500000000) (5924895293/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (81/128)) (h3 : (57101/4096) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57101/4096) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-47/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10819925/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19789698578550129207/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (19789698578550129207/2048000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3543503/1048576) (3548721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3463/1024) (2609/1048576) (by norm_num) hx2
  have hc2r : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706850857/10000000000) := cos_encl2 _ (3463/1024) (isub (-4859360707/5000000000) (-9706850857/10000000000) (imul_py (-9712801169/10000000000) (-4856385551/5000000000) pt111.1 hd2.1 (by norm_num)) (imul_nx (-1184049/2000000000) (1184049/2000000000) pt111.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177607581/5000000000) := sin_encl2 _ (3463/1024) (iadd (-2403556077/10000000000) (-1177607581/5000000000) (imul_py (-2379389303/10000000000) (-148711371/625000000) pt111.2 hd2.1 (by norm_num)) (imul_nx (-12083387/5000000000) (12083387/5000000000) pt111.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4859360707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706850857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2403556077/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1177607581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-630181253/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1565030191/2500000000) := imul_px (-630181253/1000000000) (-1565030191/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-48703551/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-379730037/2500000000) := imul_px (-48703551/312500000) (-379730037/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (369818747/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (934969809/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-48703551/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-379730037/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (1046409/2097152) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31365930147592265489/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (31365930147592265489/2048000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1441065/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5637/2048) (2007/524288) (by norm_num) hx3
  have hc3r : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-288678831/312500000) := cos_encl2 _ (5637/2048) (isub (-9266837869/10000000000) (-288678831/312500000) (imul_py (-9252314127/10000000000) (-4626123167/5000000000) pt112.1 hd3.1 (by norm_num)) (imul_px (-7261871/5000000000) (7261871/5000000000) pt112.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3829450903/10000000000) := sin_encl2 _ (5637/2048) (iadd (3758586483/10000000000) (3829450903/10000000000) (imul_nn (3794004793/10000000000) (3794032593/10000000000) pt112.2 hd3.1 (by norm_num)) (imul_nx (-3541831/1000000000) (3541831/1000000000) pt112.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9266837869/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-288678831/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758586483/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3829450903/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4663702993/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-46093159/100000000) := imul_px (-4663702993/10000000000) (-46093159/100000000) hp3 hc3 (by norm_num)
  have hi3 : (1875409471/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1927240111/10000000000) := imul_nn (1875409471/10000000000) (1927240111/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-965515523/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-108679583/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (316895839/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (408319963/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6977963/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39579397157126810379/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (39579397157126810379/2048000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (499457/1048576) (509183/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (985/2048) (4863/1048576) (by norm_num) hx4
  have hc4r : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2221745293/2500000000) := cos_encl2 _ (985/2048) (isub (8843975077/10000000000) (2221745293/2500000000) (imul_nn (8865430453/10000000000) (2216381449/2500000000) pt113.1 hd4.1 (by norm_num)) (imul_px (-1340961/625000000) (1340961/625000000) pt113.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667394269/10000000000) := sin_encl2 _ (985/2048) (iadd (2292556447/5000000000) (4667394269/10000000000) (imul_nn (925245741/2000000000) (2313139229/5000000000) pt113.2 hd4.1 (by norm_num)) (imul_px (-41115811/10000000000) (41115811/10000000000) pt113.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8843975077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2221745293/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2292556447/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4667394269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3678377321/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (747303337/2000000000) := imul_nn (3678377321/10000000000) (747303337/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (476758899/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (49059957/250000000) := imul_nn (476758899/2500000000) (49059957/250000000) hp4 hs4 (by norm_num)
  have hS4 : (1356430899/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2867080021/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (444786287/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2370718243/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6059025/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91900514237846268867/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (91900514237846268867/4096000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3761099/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7357/2048) (5685/1048576) (by norm_num) hx5
  have hc5r : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8977708359/10000000000) := cos_encl2 _ (7357/2048) (isub (-4512536389/5000000000) (-8977708359/10000000000) (imul_py (-9001456717/10000000000) (-450066221/500000000) pt114.1 hd5.1 (by norm_num)) (imul_nx (-23616061/10000000000) (23616061/10000000000) pt114.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4307023253/10000000000) := sin_encl2 _ (7357/2048) (iadd (-4404692563/10000000000) (-4307023253/10000000000) (imul_py (-2177944959/5000000000) (-2177912949/5000000000) pt114.2 hd5.1 (by norm_num)) (imul_nx (-9760529/2000000000) (9760529/2000000000) pt114.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4512536389/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8977708359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4404692563/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4307023253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3300613341/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3242263757/10000000000) := imul_px (-3300613341/10000000000) (-3242263757/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-80543323/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1555464361/10000000000) := imul_px (-80543323/500000000) (-1555464361/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-587751543/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-46897967/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (24522599/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (407626941/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5398783/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102311257452337836221/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (102311257452337836221/4096000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6426487/1048576) (6439049/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3141/512) (6281/1048576) (by norm_num) hx6
  have hc6r : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898917807/10000000000) := cos_encl2 _ (3141/512) (isub (4940512411/5000000000) (9898917807/10000000000) (imul_nn (9889882599/10000000000) (989006003/1000000000) pt115.1 hd6.1 (by norm_num)) (imul_nx (-8857777/10000000000) (8857777/10000000000) pt115.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354871367/2500000000) := sin_encl2 _ (3141/512) (iadd (-1537995481/10000000000) (-354871367/2500000000) (imul_py (-73937687/500000000) (-1478727209/10000000000) pt115.2 hd6.1 (by norm_num)) (imul_px (-59241741/10000000000) (59241741/10000000000) pt115.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4940512411/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9898917807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537995481/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354871367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (397455013/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3230303879/10000000000) := imul_nn (397455013/1250000000) (3230303879/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-501892517/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-228389919/5000000000) := imul_px (-501892517/10000000000) (-228389919/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2591888561/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2855120143/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (55586229/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (89618511/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4897011/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111113415421154095279/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (111113415421154095279/4096000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1045721/524288) (1052455/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2049/1024) (3367/524288) (by norm_num) hx7
  have hc7r : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2055945447/5000000000) := cos_encl2 _ (2049/1024) (isub (-2114357791/5000000000) (-2055945447/5000000000) (imul_py (-2085173119/5000000000) (-2085130119/5000000000) pt116.1 hd7.1 (by norm_num)) (imul_px (-912021/156250000) (912021/156250000) pt116.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9115688143/10000000000) := sin_encl2 _ (2049/1024) (iadd (906193643/1000000000) (9115688143/10000000000) (imul_nn (9088718573/10000000000) (4544453/5000000) pt116.2 hd7.1 (by norm_num)) (imul_nx (-26782143/10000000000) (26782143/10000000000) pt116.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2114357791/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2055945447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (906193643/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9115688143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-626602917/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1200197633/10000000000) := imul_px (-626602917/5000000000) (-1200197633/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (26450397/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1350745083/5000000000) := imul_nn (26450397/100000000) (1350745083/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1338682727/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (165492251/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1378106079/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (305996421/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4500213/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118738191471406926001/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (118738191471406926001/4096000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4043097/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7911/2048) (7335/1048576) (by norm_num) hx8
  have hc8r : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373188253/500000000) := cos_encl2 _ (7911/2048) (isub (-188908139/250000000) (-373188253/500000000) (imul_py (-234691787/312500000) (-1877488359/2500000000) pt117.1 hd8.1 (by norm_num)) (imul_nx (-5773547/1250000000) (5773547/1250000000) pt117.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102346399/156250000) := sin_encl2 _ (7911/2048) (iadd (-3327700463/5000000000) (-102346399/156250000) (imul_py (-3301433003/5000000000) (-825338057/1250000000) pt117.2 hd8.1 (by norm_num)) (imul_nx (-1313373/250000000) (1313373/250000000) pt117.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-188908139/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-373188253/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3327700463/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-102346399/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2060058789/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2002032551/10000000000) := imul_px (-2060058789/10000000000) (-2002032551/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1814442359/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1756975537/10000000000) := imul_px (-1814442359/10000000000) (-1756975537/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-360688031/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-347110041/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (941769799/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1302988673/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2088493/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31365930147605512921/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (31365930147605512921/1024000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2815/512) (5645/1024) hx9r (by norm_num)
  have hd9 := dtrig _ (11275/2048) (15/2048) (by norm_num) hx9
  have hc9r : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587943181/5000000000) := cos_encl2 _ (11275/2048) (isub (7072903689/10000000000) (3587943181/5000000000) (imul_nn (3562149739/5000000000) (7124490573/10000000000) pt118.1 hd9.1 (by norm_num)) (imul_nx (-51395789/10000000000) (51395789/10000000000) pt118.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3482434403/5000000000) := sin_encl2 _ (11275/2048) (iadd (-44183873/62500000) (-3482434403/5000000000) (imul_py (-438577397/625000000) (-3508525067/5000000000) pt118.2 hd9.1 (by norm_num)) (imul_px (-3261333/625000000) (3261333/625000000) pt118.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7072903689/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587943181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-44183873/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3482434403/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (352185007/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1817499401/10000000000) := imul_nn (352185007/2000000000) (1817499401/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-358106731/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-216753479/1250000000) := imul_px (-358106731/2000000000) (-216753479/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (1039548973/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (18379867/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-53047741/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-431039159/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3907573/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13147991139499957411/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (13147991139499957411/409600000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (716867/1048576) (733117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (177/256) (8125/1048576) (by norm_num) hx10
  have hc10r : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3876453979/5000000000) := cos_encl2 _ (177/256) (isub (956732903/1250000000) (3876453979/5000000000) (imul_nn (7703269959/10000000000) (7703501223/10000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-9881347/2000000000) (9881347/2000000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (804487819/1250000000) := sin_encl2 _ (177/256) (iadd (3158164187/5000000000) (804487819/1250000000) (imul_nn (3188009877/5000000000) (1594052793/2500000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-2984569/500000000) (2984569/500000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (956732903/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3876453979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3158164187/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (804487819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1782657461/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (57453287/312500000) := imul_nn (1782657461/10000000000) (57453287/312500000) hp10 hc10 (by norm_num)
  have hi10 : (1471132887/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1526193819/10000000000) := imul_nn (1471132887/10000000000) (1526193819/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1411103217/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (206805909/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (622369031/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (54757733/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (919715/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68461108986003139417/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (68461108986003139417/2048000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2109605/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4137/2048) (8539/1048576) (by norm_num) hx11
  have hc11r : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170766427/400000000) := cos_encl2 _ (4137/2048) (isub (-35328113/80000000) (-170766427/400000000) (imul_py (-4342659397/10000000000) (-4342515403/10000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-9169341/1250000000) (9169341/1250000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4521605611/5000000000) := sin_encl2 _ (4137/2048) (iadd (8972184297/10000000000) (4521605611/5000000000) (imul_nn (9007548419/10000000000) (90078471/100000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-17682061/5000000000) (17682061/5000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-35328113/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-170766427/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972184297/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4521605611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-986643617/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-936129357/10000000000) := imul_px (-986643617/10000000000) (-936129357/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1967394943/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1010235291/5000000000) := imul_nn (1967394943/10000000000) (1010235291/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1835562817/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2372765187/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1294881987/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1557812621/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3481771/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141890654609491084363/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (141890654609491084363/4096000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (845431/262144) (849801/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (3311/1024) (2185/262144) (by norm_num) hx12
  have hc12r : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-388668/390625) := cos_encl2 _ (3311/1024) (isub (-9965529453/10000000000) (-388668/390625) (imul_py (-9957888081/10000000000) (-2489385543/2500000000) pt121.1 hd12.1 (by norm_num)) (imul_nx (-1910343/2500000000) (1910343/2500000000) pt121.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833736797/10000000000) := sin_encl2 _ (3311/1024) (iadd (-9997689/100000000) (-833736797/10000000000) (imul_py (-229192193/2500000000) (-36669477/400000000) pt121.2 hd12.1 (by norm_num)) (imul_nx (-1296877/156250000) (1296877/156250000) pt121.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9965529453/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-388668/390625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9997689/100000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-833736797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2108688269/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2064900163/10000000000) := imul_px (-2108688269/10000000000) (-2064900163/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-105774659/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-173025167/10000000000) := imul_px (-105774659/5000000000) (-173025167/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-68281363/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4810391/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (9289901/39062500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (117704003/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (827451/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146461173260357663499/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (146461173260357663499/4096000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2275991/524288) (2284905/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2227/512) (4457/524288) (by norm_num) hx13
  have hc13r : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734568581/5000000000) := cos_encl2 _ (2227/512) (isub (-1814110233/5000000000) (-1734568581/5000000000) (imul_py (-354874293/1000000000) (-1774307349/5000000000) pt122.1 hd13.1 (by norm_num)) (imul_nx (-2483673/312500000) (2483673/312500000) pt122.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318634387/10000000000) := sin_encl2 _ (2227/512) (iadd (-4689654157/5000000000) (-9318634387/10000000000) (imul_py (-4674570131/5000000000) (-9348802439/10000000000) pt122.2 hd13.1 (by norm_num)) (imul_nx (-7542013/2500000000) (7542013/2500000000) pt122.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1814110233/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1734568581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4689654157/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9318634387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-365131561/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-684390309/10000000000) := imul_px (-365131561/5000000000) (-684390309/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-471950577/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-919188659/5000000000) := imul_px (-471950577/2500000000) (-919188659/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-501694287/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-75305057/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (122603087/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1104222757/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3158169/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1883660157228841079/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (1883660157228841079/51200000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2817477/524288) (2826811/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (689/128) (4667/524288) (by norm_num) hx14
  have hc14r : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3141464087/5000000000) := cos_encl2 _ (689/128) (isub (6143183567/10000000000) (3141464087/5000000000) (imul_nn (6212932789/10000000000) (776647369/1250000000) pt123.1 hd14.1 (by norm_num)) (imul_nx (-34874611/5000000000) (34874611/5000000000) pt123.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944992077/2500000000) := sin_encl2 _ (689/128) (iadd (-7890893169/10000000000) (-1944992077/2500000000) (imul_py (-7835585959/10000000000) (-3917637759/5000000000) pt123.2 hd14.1 (by norm_num)) (imul_px (-5530721/1000000000) (5530721/1000000000) pt123.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6143183567/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3141464087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7890893169/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1944992077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1156402343/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (603673883/5000000000) := imul_nn (1156402343/10000000000) (603673883/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1516339511/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-732256613/5000000000) := imul_px (-1516339511/10000000000) (-732256613/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (153013769/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (830822481/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1025927163/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-360290469/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (755813/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154632374533083675371/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (154632374533083675371/4096000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55499/1048576) (74549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (127/2048) (9525/1048576) (by norm_num) hx15
  have hc15r : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4993204137/5000000000) := cos_encl2 _ (127/2048) (isub (1994947547/2000000000) (4993204137/5000000000) (imul_nn (4990183557/5000000000) (1996155779/2000000000) pt124.1 hd15.1 (by norm_num)) (imul_px (-5629379/10000000000) (5629379/10000000000) pt124.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (142076541/2000000000) := sin_encl2 _ (127/2048) (iadd (264515689/5000000000) (142076541/2000000000) (imul_nn (619694257/10000000000) (309859913/5000000000) pt124.2 hd15.1 (by norm_num)) (imul_px (-90662879/10000000000) (90662879/10000000000) pt124.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1994947547/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4993204137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (264515689/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (142076541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (898723179/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (919015113/5000000000) := imul_nn (898723179/5000000000) (919015113/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (95331381/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (65374099/5000000000) := imul_nn (95331381/10000000000) (65374099/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1950460127/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2668852707/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-465297891/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-229542271/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2902267/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2965823/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79158794314280058521/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (79158794314280058521/2048000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499457/524288) (509183/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (985/1024) (4863/524288) (by norm_num) hx16
  have hc16r : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2897797401/5000000000) := cos_encl2 _ (985/1024) (isub (5643178213/10000000000) (2897797401/5000000000) (imul_nn (5719263489/10000000000) (2859754763/5000000000) pt125.1 hd16.1 (by norm_num)) (imul_px (-19021319/2500000000) (19021319/2500000000) pt125.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8255929149/10000000000) := sin_encl2 _ (985/1024) (iadd (8149474391/10000000000) (8255929149/10000000000) (imul_nn (4101262669/5000000000) (4101439101/5000000000) pt125.2 hd16.1 (by norm_num)) (imul_px (-53050947/10000000000) (53050947/10000000000) pt125.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5643178213/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2897797401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8149474391/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8255929149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (488102731/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1024526857/10000000000) := imul_nn (488102731/5000000000) (1024526857/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1409766113/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (729728477/5000000000) := imul_nn (1409766113/10000000000) (729728477/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2926665589/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (923344891/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (479170331/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1229914683/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2793033/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1427775/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40444828789725078719/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (40444828789725078719/1024000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1885111/1048576) (1904713/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3701/2048) (9801/1048576) (by norm_num) hx17
  have hc17r : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2250413567/10000000000) := cos_encl2 _ (3701/2048) (isub (-97290351/400000000) (-2250413567/10000000000) (imul_py (-2341387311/10000000000) (-2341285031/10000000000) pt126.1 hd17.1 (by norm_num)) (imul_px (-11358933/1250000000) (11358933/1250000000) pt126.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9743916821/10000000000) := sin_encl2 _ (3701/2048) (iadd (1939944483/2000000000) (9743916821/10000000000) (imul_nn (4860803637/5000000000) (4861015981/5000000000) pt126.2 hd17.1 (by norm_num)) (imul_nx (-21884859/10000000000) (21884859/10000000000) pt126.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97290351/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-2250413567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1939944483/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9743916821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-413980279/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-93660941/2500000000) := imul_px (-413980279/10000000000) (-93660941/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (201848483/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (829227021/5000000000) := imul_nn (201848483/1250000000) (829227021/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (251268531/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (16593679/50000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (418791639/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (115534749/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-49781037/400000000) (-922626637/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (14595594103/5000000000) (40284845831/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-7037664743/10000000000) (-1592235997/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (10454498769/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (16496637603/5000000000) := iadd (10454498769/5000000000) (16496637603/5000000000) (iadd (27946662281/10000000000) (19681109597/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35028526339/10000000000) (23143644871/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-33848071/312500000) (-384437637/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (3431424211/1250000000) (14096859357/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7603682899/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (9959517163/5000000000) := isub (7603682899/10000000000) (9959517163/5000000000) (isub (35797401613/10000000000) (23685214007/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (81/128) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (17/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (137564507/10000000000) (31048521/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (22511230913/10000000000) (23130899051/10000000000) hT hi17 (by norm_num)
  have hY := iadd (1132439771/500000000) (2910767707/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1154778583/2000000000) (-1044557303/2000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-310960133/5000000000) (-296464959/5000000000) hM hi17 (by norm_num)
  have hYI := isub (-5180962997/10000000000) (-4600866249/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-243/1024) (-235/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947635231019/10000000000) (-30401856089/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (3485168457/1000000000) (37047424317/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (14579028221/2000000000) (80628257633/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (351737983/625000000) (6144145061/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (78522948833/10000000000) (43386201347/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-766845153/5000000000) (-326424157/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-323006352123/10000000000) (-62838461767/2000000000) hw hi17 (by norm_num)
  have hZI := isub (312658618529/10000000000) (64340131099/2000000000) g3 g4 (by norm_num)
  have hPR2 : (15441349/16000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (5523558103/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11436756309/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (24086479823/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15441349/16000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11436756309/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (5/8) (81/128) (7141/512) (1427775/8388608) (15441349/16000000) (11436756309/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (81/128) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-47/128) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5409965/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt127.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6274100507/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-249036549/400000000) := imul_px (-6274100507/10000000000) (-249036549/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-310345357/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-296948327/2000000000) := imul_px (-310345357/2000000000) (-296948327/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3725899493/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (150963451/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-310345357/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-296948327/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8371277/16777216) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-57799169/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2278433563/5000000000) := imul_px (-57799169/125000000) (-2278433563/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (74375269/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1942270213/10000000000) := imul_nn (74375269/400000000) (1942270213/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-898034027/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-782780851/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (15382747/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (228764289/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (436123/1048576) := rpow_mid 4 (by norm_num) rp64 rp65 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3638082909/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3713662369/10000000000) := imul_nn (3638082909/10000000000) (3713662369/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (926500753/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1942606889/10000000000) := imul_nn (926500753/5000000000) (1942606889/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1370024441/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1465440759/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1080328223/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2400135467/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3029515/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3276034979/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1600875833/5000000000) := imul_px (-3276034979/10000000000) (-1600875833/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-397701659/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-30027313/200000000) := imul_px (-397701659/2500000000) (-30027313/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-535986097/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-67717537/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (56984981/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (898769817/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1349697/4194304) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (391182299/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3185612407/10000000000) := imul_nn (391182299/1250000000) (3185612407/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2662303/50000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-90028383/2000000000) := imul_px (-2662303/50000000) (-90028383/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (518694459/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2914742259/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3738921/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (224313951/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (612127/2097152) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1234721949/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1148379079/10000000000) := imul_px (-1234721949/10000000000) (-1148379079/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (651243023/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (669018589/2500000000) := imul_nn (651243023/2500000000) (669018589/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (679375173/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (88318159/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1321180651/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1562351129/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2250109/8388608) := rpow_mid 8 (by norm_num) rp72 rp73 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2050838869/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-196976999/1000000000) := imul_px (-2050838869/10000000000) (-196976999/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-357065929/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-850618693/5000000000) := imul_px (-357065929/2000000000) (-850618693/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-692088523/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-20340681/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (857031657/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (177933109/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4176991/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1705701787/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (893216713/5000000000) := imul_nn (1705701787/10000000000) (893216713/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1785532181/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-852394961/5000000000) := imul_px (-1785532181/10000000000) (-852394961/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (63350829/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (197878327/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-232125131/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-5626501/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1953789/8388608) := rpow_mid 10 (by norm_num) rp76 rp77 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt135.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (218916069/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1828205809/10000000000) := imul_nn (218916069/1250000000) (1828205809/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (35439289/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (374640759/2500000000) := imul_nn (35439289/250000000) (374640759/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (345617727/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (136449297/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (122267759/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (608618993/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3678865/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt136.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-242105279/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-444117901/5000000000) := imul_px (-242105279/2500000000) (-444117901/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1930881497/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (998772023/5000000000) := imul_nn (1930881497/10000000000) (998772023/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (17965207/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2522996623/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2419952533/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (200923877/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (217611/1048576) := rpow_mid 12 (by norm_num) rp80 rp81 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt137.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2070878289/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2025102929/10000000000) := imul_px (-2070878289/10000000000) (-2025102929/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-104241761/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-8563689/625000000) := imul_px (-104241761/5000000000) (-8563689/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-274357589/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (248946847/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2211469011/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (48090047/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3309809/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-746680719/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-335204111/5000000000) := imul_px (-746680719/10000000000) (-335204111/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-925351081/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-894923829/5000000000) := imul_px (-925351081/5000000000) (-894923829/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-255259577/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-5391079/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (360766849/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (25758307/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1579087/8388608) := rpow_mid 14 (by norm_num) rp84 rp85 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt139.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt139.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt139.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt139.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (276976229/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (147928471/1250000000) := imul_nn (276976229/2500000000) (147928471/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1505012209/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-179270609/1250000000) := imul_px (-1505012209/10000000000) (-179270609/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (5429163/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (25272831/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-14303067/125000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-73124761/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3023257/16777216) := rpow_mid 15 (by norm_num) rp86 rp87 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt140.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt140.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt140.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt140.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1759855719/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (450302941/2500000000) := imul_nn (1759855719/10000000000) (450302941/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (61164977/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (63739191/5000000000) := imul_nn (61164977/10000000000) (63739191/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1846722327/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (703031251/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1083080383/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-938557/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2840077/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (11337/65536) := rpow_mid 16 (by norm_num) rp88 rp89 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (244933/262144) (254523/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1951/2048) (4795/262144) (by norm_num) hx16
  have hc16r : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5944428927/10000000000) := cos_encl2 _ (1951/2048) (isub (5645328013/10000000000) (5944428927/10000000000) (imul_nn (5794393719/10000000000) (5795363221/10000000000) pt141.1 hd16.1 (by norm_num)) (imul_px (-74532853/5000000000) (74532853/5000000000) pt141.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1651093967/2000000000) := sin_encl2 _ (1951/2048) (iadd (2010523763/2500000000) (1651093967/2000000000) (imul_nn (1629620157/2000000000) (4074732051/5000000000) pt141.2 hd16.1 (by norm_num)) (imul_px (-106005733/10000000000) (106005733/10000000000) pt141.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5944428927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1651093967/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (477825589/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (257080043/2500000000) := imul_nn (477825589/5000000000) (257080043/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1361380171/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1428104577/10000000000) := imul_nn (1361380171/10000000000) (1428104577/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (560474701/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (480055647/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (69574947/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1409333437/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1365945/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1396519/8388608) := rpow_mid 17 (by norm_num) rp90 rp91 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (20212852299826352803/512000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1904835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1841/1024) (19651/1048576) (by norm_num) hx17
  have hc17r : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258512679/1250000000) := cos_encl2 _ (1841/1024) (isub (-486737937/2000000000) (-258512679/1250000000) (imul_py (-562773303/2500000000) (-450139581/2000000000) pt142.1 hd17.1 (by norm_num)) (imul_px (-182596473/10000000000) (182596473/10000000000) pt142.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446380521/2500000000) := sin_encl2 _ (1841/1024) (iadd (1212429647/1250000000) (2446380521/2500000000) (imul_nn (1948324827/2000000000) (77946681/80000000) pt142.2 hd17.1 (by norm_num)) (imul_nx (-42186959/10000000000) (42186959/10000000000) pt142.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-258512679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2446380521/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-101288971/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-336755849/10000000000) := imul_px (-101288971/2500000000) (-336755849/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1579391683/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (407268629/2500000000) := imul_nn (1579391683/10000000000) (407268629/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2397217621/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3503689327/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1857691471/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3038407953/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2633665/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (2693817/16777216) := rpow_mid 18 (by norm_num) rp92 rp93 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (10310317356882000911/256000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700671/1048576) (2740865/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2657/1024) (20097/1048576) (by norm_num) hx18
  have hc18r : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1055043677/1250000000) := cos_encl2 _ (2657/1024) (isub (-1080156189/1250000000) (-1055043677/1250000000) (imul_py (-8541583871/10000000000) (-8540015057/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-99665641/10000000000) (99665641/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5363837259/10000000000) := sin_encl2 _ (2657/1024) (iadd (1258866573/2500000000) (5363837259/10000000000) (imul_nn (5199174227/10000000000) (1300032331/2500000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-32741587/2000000000) (32741587/2000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1055043677/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5363837259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-693736817/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-662477399/5000000000) := imul_px (-693736817/5000000000) (-662477399/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (158092157/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (172247839/2000000000) := imul_nn (158092157/2000000000) (172247839/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1009743987/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2178734529/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (41377379/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (974911787/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2544005/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2603209/16777216) := rpow_mid 19 (by norm_num) rp94 rp95 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1745103/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6857/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436326659/2500000000) := cos_encl2 _ (6857/2048) (isub (-1228460817/1250000000) (-2436326659/2500000000) (imul_py (-305857467/312500000) (-2446388557/2500000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-5030949/1250000000) (5030949/1250000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929196197/5000000000) := sin_encl2 _ (6857/2048) (iadd (-2242938623/10000000000) (-929196197/5000000000) (imul_py (-2050862971/10000000000) (-1025234023/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-48018913/2500000000) (48018913/2500000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2436326659/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-929196197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-190612093/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-738862419/5000000000) := imul_px (-190612093/1250000000) (-738862419/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-174010933/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-70449107/2500000000) := imul_px (-174010933/5000000000) (-70449107/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-515152757/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (701009691/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (230013039/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (22611567/62500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (307721/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (630017/4194304) := rpow_mid 20 (by norm_num) rp146 rp147 h1 h2
  have hx20r : (85489211890383359313/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21392524165455448067/512000000000000000) := imul_nn (85489211890383359313/2048000000000000000) (21392524165455448067/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (530011/131072) (535205/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (4161/1024) (2597/131072) (by norm_num) hx20
  have hc20r : (-775133137/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1471038381/2500000000) := cos_encl2 _ (4161/1024) (isub (-775133137/1250000000) (-1471038381/2500000000) (imul_py (-1208640483/2000000000) (-1208403241/2000000000) pt145.1 hd20.1 (by norm_num)) (imul_nx (-157862681/10000000000) (157862681/10000000000) pt145.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1617430479/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3923057023/5000000000) := sin_encl2 _ (4161/1024) (iadd (-1617430479/2000000000) (-3923057023/5000000000) (imul_py (-995926897/1250000000) (-1593170253/2000000000) pt145.2 hd20.1 (by norm_num)) (imul_nx (-119737219/10000000000) (119737219/10000000000) pt145.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-775133137/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1471038381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1617430479/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3923057023/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-186289617/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-215849591/2500000000) := imul_px (-186289617/2000000000) (-215849591/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-121475303/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1151282339/10000000000) := imul_px (-121475303/1000000000) (-1151282339/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-723300421/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-162388673/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (13567217/125000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2466568381/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (596503/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1221725/8388608) := rpow_mid 21 (by norm_num) rp149 rp150 h1 h2
  have hx21r : (86881536805286440297/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (135880842048683557/3200000000000000) := imul_nn (86881536805286440297/2048000000000000000) (135880842048683557/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2476479/524288) (2497601/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9715/2048) (10561/524288) (by norm_num) hx21
  have hc21r : (55591317/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (256959683/5000000000) := cos_encl2 _ (9715/2048) (isub (55591317/5000000000) (256959683/5000000000) (imul_nn (312519291/10000000000) (312582709/10000000000) pt148.1 hd21.1 (by norm_num)) (imul_nx (-201336657/10000000000) (201336657/10000000000) pt148.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-5000704961/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986789081/10000000000) := sin_encl2 _ (9715/2048) (iadd (-5000704961/5000000000) (-9986789081/10000000000) (imul_py (-9995113409/10000000000) (-4996542797/5000000000) pt148.2 hd21.1 (by norm_num)) (imul_px (-6296513/10000000000) (6296513/10000000000) pt148.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (55591317/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (256959683/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-5000704961/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9986789081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1976513/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (14969543/2000000000) := imul_nn (1976513/1250000000) (14969543/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-364153759/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-710147577/5000000000) := imul_px (-364153759/2500000000) (-710147577/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-715394369/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-43770479/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-92809419/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1046273227/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (31460031/10000000000) (26268387/500000000) hM hS21 (by norm_num)
  have e2 := imul_px (-2588875239/5000000000) (7296325307/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (41506773/1250000000) (314360403/2000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-4814236263/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (16689820369/10000000000) := iadd (-4814236263/10000000000) (16689820369/10000000000) (iadd (-5146290447/10000000000) (7559009177/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19955590583/10000000000) (-1219802889/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-384178451/10000000000) (27262767/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-7647228939/2500000000) (-14913099117/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (1216786727/1250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (14876645659/5000000000) := isub (1216786727/1250000000) (14876645659/5000000000) (isub (-10045952209/5000000000) (-417812219/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (81/128) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (17/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-13741573/5000000000) (-2841237/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-20315796821/10000000000) (-154613353/78125000) hT hi21 (by norm_num)
  have hY := iadd (-20343279967/10000000000) (-9898095829/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (110163577/5000000000) (1043920963/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (51041857/1000000000) (267425417/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-1965773/62500000) (533502393/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1176147461/5000000000) (-2274169921/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-973807239533/5000000000) (-1943860590457/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7402481079/2000000000) (39226684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7288724673/5000000000) (-3073652581/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-22319601/39062500) (-2628427001/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (-10145633601/5000000000) (-8330506583/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (146311/25000000) (293602771/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (276085577667/10000000000) (141846226727/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-141816964527/5000000000) (-17236998431/625000000) g3 g4 (by norm_num)
  have hPR2 : (625417333/1250000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (6707100697/2500000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4171005577/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (360201757/125000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (625417333/1250000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4171005577/5000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (81/128) (41/64) (7141/512) (1221725/8388608) (625417333/1250000000) (4171005577/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp151 rp152 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6253548957/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6206440421/10000000000) := imul_px (-6253548957/10000000000) (-6206440421/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-296955133/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-141982263/1000000000) := imul_px (-296955133/2000000000) (-141982263/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3746451043/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3793559579/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-296955133/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-141982263/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp153 rp154 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2278505699/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-897829479/2000000000) := imul_px (-2278505699/5000000000) (-897829479/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (381824881/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (398592913/2000000000) := imul_nn (381824881/2000000000) (398592913/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-162112071/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-86948477/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (21217437/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (114628387/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp155 rp156 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (28389933/78125000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1853520823/5000000000) := imul_nn (28389933/78125000) (1853520823/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (441510229/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (115819063/625000000) := imul_nn (441510229/2500000000) (115819063/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2823351069/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (301145383/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (273798707/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2426246943/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp157 rp158 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3265707551/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-399227613/1250000000) := imul_px (-3265707551/10000000000) (-399227613/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-375727663/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-70782913/500000000) := imul_px (-375727663/2500000000) (-70782913/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-221178241/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-91183537/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (171869751/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1010588683/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp159 rp160 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (384082273/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3129689671/10000000000) := imul_nn (384082273/1250000000) (3129689671/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-299969801/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-517703263/10000000000) := imul_px (-299969801/5000000000) (-517703263/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1315150851/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2947322597/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (43769701/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (24644271/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp161 rp162 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1148498737/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-106328487/1000000000) := imul_px (-1148498737/10000000000) (-106328487/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (259570533/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (666157253/2500000000) := imul_nn (259570533/1000000000) (666157253/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (296360593/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1884037727/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (670811183/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (49336163/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp163 rp164 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-257929387/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-992334439/5000000000) := imul_px (-257929387/1250000000) (-992334439/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-212737471/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1619067867/10000000000) := imul_px (-212737471/1250000000) (-1619067867/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-581632131/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-100631151/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (245336241/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (307689313/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp165 rp166 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (813009133/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1706458123/10000000000) := imul_nn (813009133/5000000000) (1706458123/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1803806167/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1724542973/10000000000) := imul_px (-1803806167/10000000000) (-1724542973/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (208877227/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (401456743/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-822461203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-23262051/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp167 rp168 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (352629317/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (229703239/1250000000) := imul_nn (352629317/2000000000) (229703239/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1338385171/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (28361091/200000000) := imul_nn (1338385171/10000000000) (28361091/200000000) hp10 hs10 (by norm_num)
  have hS10 : (35094159/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (860863221/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (503832/9765625) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (615979071/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp169 rp170 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-222448699/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-811067933/10000000000) := imul_px (-222448699/2500000000) (-811067933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (961598253/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (248416959/1250000000) := imul_nn (961598253/5000000000) (248416959/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (479434481/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2632384951/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1219560237/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1609646907/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-508622489/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-995867169/5000000000) := imul_px (-508622489/2500000000) (-995867169/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-137059789/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-17063899/2500000000) := imul_px (-137059789/10000000000) (-17063899/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-3648501/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (640650613/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (460412137/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1575519109/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp173 rp174 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-791972151/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-71640061/1000000000) := imul_px (-791972151/10000000000) (-71640061/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1790464479/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-432271573/2500000000) := imul_px (-1790464479/10000000000) (-432271573/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-908724183/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-75749997/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (255798103/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (710975963/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1033921819/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (554046587/5000000000) := imul_nn (1033921819/10000000000) (554046587/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-756150083/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1443977619/10000000000) := imul_px (-756150083/5000000000) (-1443977619/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (31299409/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1032343177/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-25017599/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-22025693/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp177 rp178 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1726276899/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (35291247/200000000) := imul_nn (1726276899/10000000000) (35291247/200000000) hp15 hc15 (by norm_num)
  have hi15 : (-308691/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (61900967/10000000000) := imul_px (-308691/2000000000) (61900967/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (370294907/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2796905527/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-200449483/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (19937637/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (3952325223551469271/102400000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (941261/1048576) (979763/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (469/512) (19251/1048576) (by norm_num) hx16
  have hc16r : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15588687/25000000) := cos_encl2 _ (469/512) (isub (5943205171/10000000000) (15588687/25000000) (imul_nn (761103353/1250000000) (6089853147/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-145621653/10000000000) (145621653/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8043619703/10000000000) := sin_encl2 _ (469/512) (iadd (195466837/250000000) (8043619703/10000000000) (imul_nn (7930478217/10000000000) (3965907483/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-111804737/10000000000) (111804737/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (15588687/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8043619703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (98451821/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1055554137/10000000000) := imul_nn (98451821/1000000000) (1055554137/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1295197827/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (170205083/1250000000) := imul_nn (1295197827/10000000000) (170205083/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (567198549/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (240778729/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (73237603/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (700757969/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp181 rp182 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (2019372810975397969/51200000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (912987/524288) (932773/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3605/2048) (9893/524288) (by norm_num) hx17
  have hc17r : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-424402299/2500000000) := cos_encl2 _ (3605/2048) (isub (-2068579691/10000000000) (-424402299/2500000000) (imul_py (-2942597/15625000) (-1882926807/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185317611/10000000000) (185317611/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4928300671/5000000000) := sin_encl2 _ (3605/2048) (iadd (1222972609/1250000000) (4928300671/5000000000) (imul_nn (4909658449/5000000000) (2455266329/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-17768013/5000000000) (17768013/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2068579691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-424402299/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1222972609/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4928300671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-336834343/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-270375971/10000000000) := imul_px (-336834343/10000000000) (-270375971/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1558249837/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1604986187/10000000000) := imul_nn (1558249837/10000000000) (1604986187/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1249579201/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3582083693/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1851200249/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (24052017/80000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-40228479/312500000) (-7028883/80000000) hM hS17 (by norm_num)
  have e2 := imul_nn (25770370653/10000000000) (41892847237/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-5726183831/10000000000) (-4596391507/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9378437747/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (7283569071/2000000000) := iadd (9378437747/5000000000) (7283569071/2000000000) (iadd (979322373/400000000) (20507118431/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34790530293/10000000000) (24956524011/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-540230851/5000000000) (-650812587/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (26490247229/10000000000) (27284765179/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (8156577701/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4900652499/2000000000) := isub (8156577701/10000000000) (4900652499/2000000000) (isub (221508393/62500000) (12748377431/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (23763513/2500000000) (121049843/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (21692237721/10000000000) (22364009189/10000000000) hT hi17 (by norm_num)
  have hY := iadd (21787291773/10000000000) (2810632379/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4693477367/10000000000) (-235242277/625000000) hT hr17 (by norm_num)
  have v2 := imul_py (-576791911/10000000000) (-4279861/78125000) hM hi17 (by norm_num)
  have hYI := isub (-4145655159/10000000000) (-3187084521/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1943916742803/10000000000) (-60630197823/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (7830505371/2000000000) (41366806031/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (26228717773/5000000000) (65477791891/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3050470929/5000000000) (6639315229/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (14639594351/2500000000) (901463839/125000000) g1 g2 (by norm_num)
  have g3 := imul_px (-696688047/5000000000) (-529295123/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-38999494011/1250000000) (-302326386799/10000000000) hw hi17 (by norm_num)
  have hZI := isub (60186602141/2000000000) (155468680921/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7801396847/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (258777147/100000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5612640889/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (2810029283/1000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7801396847/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5612640889/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (41/64) (83/128) (28537/2048) (2731895/16777216) (7801396847/10000000000) (5612640889/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp183 rp184 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (988081305886874457/102400000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3529533/1048576) (3539139/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6903/2048) (4803/1048576) (by norm_num) hx2
  have hc2r : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2432102281/2500000000) := cos_encl2 _ (6903/2048) (isub (-9749308239/10000000000) (-2432102281/2500000000) (imul_py (-1947781953/2000000000) (-4869403799/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5199237/5000000000) (5199237/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-278191171/1250000000) := sin_encl2 _ (6903/2048) (iadd (-462954259/2000000000) (-278191171/1250000000) (imul_py (-7094257/31250000) (-2270138423/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-8921811/2000000000) (8921811/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9749308239/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2432102281/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-462954259/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-278191171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-194368011/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-385807643/625000000) := imul_px (-194368011/312500000) (-385807643/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-1476757059/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-70607741/500000000) := imul_px (-1476757059/10000000000) (-70607741/500000000) hp2 hs2 (by norm_num)
  have hS2 : (118131989/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (239192357/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1476757059/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-70607741/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp185 rp186 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (1566071817495062239/102400000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859429/1048576) (2874971/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (175/64) (7771/1048576) (by norm_num) hx3
  have hc3r : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9152659521/10000000000) := cos_encl2 _ (175/64) (isub (-9211615133/10000000000) (-9152659521/10000000000) (imul_py (-9182263407/10000000000) (-9182011247/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-14675863/5000000000) (14675863/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4028610189/10000000000) := sin_encl2 _ (175/64) (iadd (3892401859/10000000000) (4028610189/10000000000) (imul_nn (1980225821/5000000000) (1980280203/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-68049783/10000000000) (68049783/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9211615133/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9152659521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3892401859/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4028610189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2259033187/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4450782223/10000000000) := imul_px (-2259033187/5000000000) (-4450782223/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1892808637/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1975932339/10000000000) := imul_nn (1892808637/10000000000) (1975932339/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-368921363/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-623704511/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (208025789/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (563777519/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (1976162611775074629/102400000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (235315/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (469/1024) (4813/524288) (by norm_num) hx4
  have hc4r : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1801988451/2000000000) := cos_encl2 _ (469/1024) (isub (8928382737/10000000000) (1801988451/2000000000) (imul_nn (358758941/400000000) (8969351467/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-10147697/2500000000) (10147697/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125990123/2500000000) := sin_encl2 _ (469/1024) (iadd (867819129/2000000000) (1125990123/2500000000) (imul_nn (4421434911/10000000000) (2210810613/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41169633/5000000000) (41169633/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928382737/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1801988451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (867819129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1125990123/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3594767433/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3667109379/10000000000) := imul_nn (3594767433/10000000000) (3667109379/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (218377171/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (916571677/5000000000) := imul_nn (218377171/1250000000) (916571677/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2856924707/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (760851217/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1081534473/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2396920873/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp189 rp190 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (4588507488346959117/204800000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (931991/262144) (937577/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7303/2048) (2793/262144) (by norm_num) hx5
  have hc5r : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534392429/5000000000) := cos_encl2 _ (7303/2048) (isub (-9157032133/10000000000) (-4534392429/5000000000) (imul_py (-4556583561/5000000000) (-9112649869/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-43865011/10000000000) (43865011/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4019730781/10000000000) := sin_encl2 _ (7303/2048) (iadd (-4214156019/10000000000) (-4019730781/10000000000) (imul_py (-51463253/125000000) (-12865083/31250000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-97095779/10000000000) (97095779/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9157032133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534392429/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4214156019/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4019730781/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3224902329/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-49279903/156250000) := imul_px (-3224902329/10000000000) (-49279903/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-185516461/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-349492367/2500000000) := imul_px (-185516461/1250000000) (-349492367/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-183988811/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-27627231/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (339468629/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (199790281/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (5108306246766521971/204800000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3194481/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12503/2048) (6287/524288) (by norm_num) hx6
  have hc6r : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931445727/5000000000) := cos_encl2 _ (12503/2048) (isub (4909835419/5000000000) (4931445727/5000000000) (imul_nn (2460231837/2500000000) (76887773/78125000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2125651/1000000000) (2125651/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-413621963/2500000000) := sin_encl2 _ (12503/2048) (iadd (-7562589/40000000) (-413621963/2500000000) (imul_py (-443157819/2500000000) (-886251913/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-59007987/5000000000) (59007987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4909835419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931445727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7562589/40000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-413621963/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (378743331/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3086185221/10000000000) := imul_nn (378743331/1250000000) (3086185221/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-591600103/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-12762673/250000000) := imul_px (-591600103/10000000000) (-12762673/250000000) hp6 hs6 (by norm_num)
  have hS6 : (1330984513/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2975676297/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17467431/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97688897/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp193 rp194 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (5547789834954034529/204800000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050767/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (63/32) (13617/1048576) (by norm_num) hx7
  have hc7r : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-938821673/2500000000) := cos_encl2 _ (63/32) (isub (-3995041267/10000000000) (-938821673/2500000000) (imul_py (-775065473/2000000000) (-1937500297/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-59856951/5000000000) (59856951/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9268885133/10000000000) := sin_encl2 _ (63/32) (iadd (2291864099/2500000000) (9268885133/10000000000) (imul_nn (9217782107/10000000000) (4609279711/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-50325711/10000000000) (50325711/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3995041267/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-938821673/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2291864099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9268885133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1131171001/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-130905321/1250000000) := imul_px (-1131171001/10000000000) (-130905321/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (319567831/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2624426977/10000000000) := imul_nn (319567831/1250000000) (2624426977/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (61231921/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1928433729/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2643879803/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1556435731/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp195 rp196 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (5928487835326546751/204800000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4000163/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7841/2048) (14429/1048576) (by norm_num) hx8
  have hc8r : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382169209/500000000) := cos_encl2 _ (7841/2048) (isub (-7818665247/10000000000) (-382169209/500000000) (imul_py (-1546278141/2000000000) (-3865329361/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-43637271/5000000000) (43637271/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3117688261/5000000000) := sin_encl2 _ (7841/2048) (iadd (-6448753633/10000000000) (-3117688261/5000000000) (imul_py (-1268473063/2000000000) (-158544121/250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-53194159/5000000000) (53194159/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7818665247/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-382169209/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6448753633/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3117688261/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2030184409/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1952687077/10000000000) := imul_px (-2030184409/10000000000) (-1952687077/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-418618737/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-796488759/5000000000) := imul_px (-418618737/2500000000) (-796488759/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-31211649/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-6063337/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (193880971/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (189986743/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (1566071817495723671/51200000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2875133/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11201/2048) (7677/524288) (by norm_num) hx9
  have hc9r : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6972795873/10000000000) := cos_encl2 _ (11201/2048) (isub (422447113/625000000) (6972795873/10000000000) (imul_nn (1716401697/2500000000) (6866342893/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-5322649/500000000) (5322649/500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7168708649/10000000000) := sin_encl2 _ (11201/2048) (iadd (-7370571843/10000000000) (-7168708649/10000000000) (imul_py (-7270029937/10000000000) (-1453850111/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-50270953/5000000000) (50270953/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (422447113/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6972795873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7370571843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7168708649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1598344647/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (67096609/400000000) := imul_nn (1598344647/10000000000) (67096609/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-1773106463/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-847596269/5000000000) := imul_px (-1773106463/10000000000) (-847596269/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (1098958263/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1653161877/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-100462701/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-87649297/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp199 rp200 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (656467010012335661/20480000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (10455/16384) (10953/16384) hx10r (by norm_num)
  have hd10 := dtrig _ (669/1024) (249/16384) (by norm_num) hx10
  have hc10r : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8033076009/10000000000) := cos_encl2 _ (669/1024) (isub (7847407073/10000000000) (8033076009/10000000000) (imul_nn (7939783021/10000000000) (7940700061/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23093987/2500000000) (23093987/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3099471963/5000000000) := sin_encl2 _ (669/1024) (iadd (5956880359/10000000000) (3099471963/5000000000) (imul_nn (1215512233/2000000000) (75978289/125000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60340403/5000000000) (60340403/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7847407073/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8033076009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5956880359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3099471963/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (69268517/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1804864867/10000000000) := imul_nn (69268517/400000000) (1804864867/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (657262113/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1392773589/10000000000) := imul_nn (657262113/5000000000) (1392773589/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (707667797/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (432253343/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (255411309/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (243494999/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp201 rp202 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (3418199711372742167/102400000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1030187/524288) (1046997/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4057/2048) (8405/524288) (by norm_num) hx11
  have hc11r : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-30720311/80000000) := cos_encl2 _ (4057/2048) (isub (-1033645721/2500000000) (-30720311/80000000) (imul_py (-3987567083/10000000000) (-996763669/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-147015801/10000000000) (147015801/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9234493273/10000000000) := sin_encl2 _ (4057/2048) (iadd (1821092671/2000000000) (9234493273/10000000000) (imul_nn (9169389101/10000000000) (9170567527/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-31962873/5000000000) (31962873/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1033645721/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-30720311/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1821092671/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9234493273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-873280829/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-398007569/5000000000) := imul_px (-873280829/10000000000) (-398007569/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1887503463/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (487613029/2500000000) := imul_nn (1887503463/10000000000) (487613029/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1957390359/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1331005803/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2398326081/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3167927111/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp203 rp204 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (7084468858542916613/204800000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3330059/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3269/1024) (17397/1048576) (by norm_num) hx12
  have hc12r : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307017/10000000000) := cos_encl2 _ (3269/1024) (isub (-4997763791/5000000000) (-9977307017/10000000000) (imul_py (-2496776143/2500000000) (-9985730027/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-842301/1000000000) (842301/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85479151/2500000000) := sin_encl2 _ (3269/1024) (iadd (-673380023/10000000000) (-85479151/2500000000) (imul_py (-507683251/10000000000) (-7931459/156250000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41424193/2500000000) (41424193/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4997763791/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-673380023/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-85479151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-62355457/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-488360203/2500000000) := imul_px (-62355457/312500000) (-488360203/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-67212331/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-66943299/10000000000) := imul_px (-67212331/5000000000) (-66943299/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7596853/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (354285397/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2263901419/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (775245953/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp205 rp206 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (7312670618120167749/204800000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498883/1048576) (4534845/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4411/1024) (17981/1048576) (by norm_num) hx13
  have hc13r : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1889943889/5000000000) := cos_encl2 _ (4411/1024) (isub (-511964163/1250000000) (-1889943889/5000000000) (imul_py (-787618009/2000000000) (-3937511037/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-157623259/10000000000) (157623259/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-570190063/625000000) := sin_encl2 _ (4411/1024) (iadd (-9259453351/10000000000) (-570190063/625000000) (imul_py (-287247591/312500000) (-9190571447/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-67530439/10000000000) (67530439/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-511964163/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1889943889/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9259453351/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-570190063/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-194065029/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-702187631/10000000000) := imul_px (-194065029/2500000000) (-702187631/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1754943229/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1694782207/10000000000) := imul_px (-1754943229/10000000000) (-1694782207/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-814244381/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (6383163/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (50895819/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (281240321/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp207 rp208 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (94049405584130329/2560000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1395075/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10935/2048) (4605/262144) (by norm_num) hx14
  have hc14r : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6009165811/10000000000) := cos_encl2 _ (10935/2048) (isub (2861873381/5000000000) (6009165811/10000000000) (imul_nn (5866003671/10000000000) (2933454451/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-142256909/10000000000) (142256909/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1998449511/2500000000) := sin_encl2 _ (10935/2048) (iadd (-820117177/1000000000) (-1998449511/2500000000) (imul_py (-8098109653/10000000000) (-8096860161/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-103062117/10000000000) (103062117/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2861873381/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6009165811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-820117177/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1998449511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1012823003/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1085480921/10000000000) := imul_nn (1012823003/10000000000) (1085480921/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1481439481/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1414510963/10000000000) := imul_px (-1481439481/10000000000) (-1414510963/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (99289311/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (272966021/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-972481291/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4154679/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (7720651123339723621/204800000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587481/1048576) (6625191/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12903/2048) (18855/1048576) (by norm_num) hx15
  have hc15r : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000806373/5000000000) := cos_encl2 _ (12903/2048) (isub (2498461041/2500000000) (5000806373/5000000000) (imul_nn (4998460117/5000000000) (2499634169/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-307607/1000000000) (307607/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (350857251/10000000000) := sin_encl2 _ (12903/2048) (iadd (-8748367/10000000000) (350857251/10000000000) (imul_nn (171040613/10000000000) (171068271/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-8989449/500000000) (8989449/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2498461041/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000806373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-8748367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (350857251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (211267351/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1727621779/10000000000) := imul_nn (211267351/1250000000) (1727621779/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-188893/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (60605089/10000000000) := imul_px (-188893/1250000000) (60605089/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (188871743/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2819485863/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-194798487/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (52295731/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp211 rp212 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (3952325223551469271/102400000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (941261/1048576) (979763/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (469/512) (19251/1048576) (by norm_num) hx16
  have hc16r : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15588687/25000000) := cos_encl2 _ (469/512) (isub (5943205171/10000000000) (15588687/25000000) (imul_nn (761103353/1250000000) (6089853147/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-145621653/10000000000) (145621653/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8043619703/10000000000) := sin_encl2 _ (469/512) (iadd (195466837/250000000) (8043619703/10000000000) (imul_nn (7930478217/10000000000) (3965907483/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-111804737/10000000000) (111804737/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5943205171/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (15588687/25000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (195466837/250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8043619703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (963421999/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (516467913/5000000000) := imul_nn (963421999/10000000000) (516467913/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (633722193/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1332463561/10000000000) := imul_nn (633722193/5000000000) (1332463561/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2852139429/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3852421689/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (293451951/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (346189823/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1354367001/10000000000) (-61276433/625000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2042557403/5000000000) (19295349569/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (963421999/625000000) (516467913/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (18145499789/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (34841899857/10000000000) := iadd (18145499789/10000000000) (34841899857/10000000000) (iadd (546149561/2000000000) (18314926641/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (992608583/250000000) (26839979917/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-486829439/10000000000) (-25218527/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (633722193/312500000) (1332463561/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4621450113/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (33887679097/10000000000) := isub (4621450113/2500000000) (33887679097/10000000000) (isub (9951304357/2500000000) (54166789273/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-181570751/5000000000) (-41397039/1250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4410991143/2500000000) (18566656563/10000000000) hT hi16 (by norm_num)
  have hY := iadd (1728082307/1000000000) (18235480251/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (67058499/50000000) (14393012533/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-468444221/10000000000) (-435684007/10000000000) hM hi16 (by norm_num)
  have hYI := isub (13847383807/10000000000) (7430728377/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-485973387361/2500000000) (-1940143136977/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10331916809/2500000000) (10886001587/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-50197932229/2500000000) (-186917657937/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (2619025991/5000000000) (362630011/625000000) hwi hi16 (by norm_num)
  have hZ := iadd (-97776838467/5000000000) (-181115577761/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1990799189/5000000000) (4497816417/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-25901673211/1000000000) (-245902352699/10000000000) hw hi16 (by norm_num)
  have hZI := isub (249883951077/10000000000) (263514548527/10000000000) g3 g4 (by norm_num)
  have hPR2 : (500578183/625000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (12629089011/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6178275493/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (28336458801/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (500578183/625000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6178275493/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (83/128) (21/32) (28537/2048) (2779225/16777216) (500578183/625000000) (6178275493/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (83/128)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-45/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10703373/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp151 rp152 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt127.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3120108333/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-123845807/200000000) := imul_px (-3120108333/5000000000) (-123845807/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-771673273/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1476723209/10000000000) := imul_px (-771673273/5000000000) (-1476723209/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1879891667/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (76154193/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-771673273/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1476723209/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8228799/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp153 rp154 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-916883359/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-282370207/625000000) := imul_px (-916883359/2000000000) (-282370207/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1843491111/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (481417831/2500000000) := imul_nn (1843491111/10000000000) (481417831/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-824633461/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-355106831/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (60028913/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (89789623/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6828439/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp155 rp156 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3598893437/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3673658623/10000000000) := imul_nn (3598893437/10000000000) (3673658623/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (229130119/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (480420259/2500000000) := imul_nn (229130119/1250000000) (480420259/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (346782497/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2963444961/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2133185517/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2370629151/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1477139/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp157 rp158 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-647020247/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3161745543/10000000000) := imul_px (-647020247/2000000000) (-3161745543/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1570929659/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-185325747/1250000000) := imul_px (-1570929659/10000000000) (-185325747/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-460841259/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-99150291/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (281127929/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (35520927/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5249733/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp159 rp160 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (617191423/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (25130641/80000000) := imul_nn (617191423/2000000000) (25130641/80000000) hp6 hc6 (by norm_num)
  have hi6 : (-262529509/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-443884683/10000000000) := imul_px (-262529509/5000000000) (-443884683/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (164069741/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2943029543/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (929921/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (111034623/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4750359/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp161 rp162 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1216093013/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1131053131/10000000000) := imul_px (-1216093013/10000000000) (-1131053131/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2565670077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (329462367/1250000000) := imul_nn (2565670077/10000000000) (329462367/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1409022843/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (452994103/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2602866917/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (769959357/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4356345/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp163 rp164 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1008895259/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-193802861/1000000000) := imul_px (-1008895259/5000000000) (-193802861/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1756559857/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1673823209/10000000000) := imul_px (-1756559857/10000000000) (-1673823209/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-24350707/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-63026099/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (42315353/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1406014219/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4036017/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp165 rp166 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (838335863/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1756029777/10000000000) := imul_nn (838335863/5000000000) (1756029777/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1755143871/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-83788769/500000000) := imul_px (-1755143871/10000000000) (-83788769/500000000) hp9 hs9 (by norm_num)
  have hS9 : (1067904051/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1629977579/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-908836811/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-269761161/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1884743/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp167 rp168 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt135.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (107506623/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1795612229/10000000000) := imul_nn (107506623/625000000) (1795612229/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1392299177/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (735923193/5000000000) := imul_nn (1392299177/10000000000) (735923193/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2788010019/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (214099363/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (241731183/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (48083409/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1771787/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp169 rp170 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt136.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-950448203/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-435875373/5000000000) := imul_px (-950448203/10000000000) (-435875373/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1895045641/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (245058957/1250000000) := imul_nn (1895045641/10000000000) (245058957/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (229695227/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1276919531/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2378508007/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3162556881/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (418647/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt137.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-6347073/31250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1986168017/10000000000) := imul_px (-6347073/31250000) (-1986168017/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-51118799/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-134384677/10000000000) := imul_px (-51118799/2500000000) (-134384677/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-24187693/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (113534209/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2174032811/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (757043051/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3179779/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp173 rp174 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-365933581/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-657107889/10000000000) := imul_px (-365933581/5000000000) (-657107889/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1813985691/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1754338591/10000000000) := imul_px (-1813985691/10000000000) (-1754338591/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-462684353/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-22359211/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4500589/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1273833613/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1515295/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3093727/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt139.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt139.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt139.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt139.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (271324117/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1159278253/10000000000) := imul_nn (271324117/2500000000) (1159278253/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-147430031/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-351224651/2500000000) := imul_px (-147430031/1000000000) (-351224651/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (79963881/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1069841409/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-111425319/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-131064991/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (724499/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2959967/16777216) := rpow_mid 15 (by norm_num) rp177 rp178 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt140.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt140.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt140.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt140.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (861506809/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1763504519/10000000000) := imul_nn (861506809/5000000000) (1763504519/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (11976901/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (124809701/10000000000) := imul_nn (11976901/2000000000) (124809701/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (94147069/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (354168241/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-210873737/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-625529/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (694805/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1420041/8388608) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (244933/262144) (254523/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1951/2048) (4795/262144) (by norm_num) hx16
  have hc16r : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5944428927/10000000000) := cos_encl2 _ (1951/2048) (isub (5645328013/10000000000) (5944428927/10000000000) (imul_nn (5794393719/10000000000) (5795363221/10000000000) pt141.1 hd16.1 (by norm_num)) (imul_px (-74532853/5000000000) (74532853/5000000000) pt141.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1651093967/2000000000) := sin_encl2 _ (1951/2048) (iadd (2010523763/2500000000) (1651093967/2000000000) (imul_nn (1629620157/2000000000) (4074732051/5000000000) pt141.2 hd16.1 (by norm_num)) (imul_px (-106005733/10000000000) (106005733/10000000000) pt141.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5944428927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1651093967/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (467586771/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (503142643/5000000000) := imul_nn (467586771/5000000000) (503142643/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (666104299/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (279500619/2000000000) := imul_nn (666104299/5000000000) (279500619/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1409057461/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1919815607/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (277839913/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (278249561/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2672085/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2731895/16777216) := rpow_mid 17 (by norm_num) rp181 rp182 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (20212852299826352803/512000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1904835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1841/1024) (19651/1048576) (by norm_num) hx17
  have hc17r : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258512679/1250000000) := cos_encl2 _ (1841/1024) (isub (-486737937/2000000000) (-258512679/1250000000) (imul_py (-562773303/2500000000) (-450139581/2000000000) pt142.1 hd17.1 (by norm_num)) (imul_px (-182596473/10000000000) (182596473/10000000000) pt142.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446380521/2500000000) := sin_encl2 _ (1841/1024) (iadd (1212429647/1250000000) (2446380521/2500000000) (imul_nn (1948324827/2000000000) (77946681/80000000) pt142.2 hd17.1 (by norm_num)) (imul_nx (-42186959/10000000000) (42186959/10000000000) pt142.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-258512679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2446380521/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-396286529/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-329383779/10000000000) := imul_px (-396286529/10000000000) (-329383779/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (96551033/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1593412093/10000000000) := imul_nn (96551033/625000000) (1593412093/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2421828393/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (702049487/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1822656441/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1492329949/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2574861/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1316835/8388608) := rpow_mid 18 (by norm_num) rp213 rp214 h1 h2
  have hx18r : (10310317356882000911/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1032007236157145273/25600000000000000) := imul_nn (10310317356882000911/256000000000000000) (1032007236157145273/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2700671/1048576) (2740865/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2657/1024) (20097/1048576) (by norm_num) hx18
  have hc18r : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1055043677/1250000000) := cos_encl2 _ (2657/1024) (isub (-1080156189/1250000000) (-1055043677/1250000000) (imul_py (-8541583871/10000000000) (-8540015057/10000000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-99665641/10000000000) (99665641/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5363837259/10000000000) := sin_encl2 _ (2657/1024) (iadd (1258866573/2500000000) (5363837259/10000000000) (imul_nn (5199174227/10000000000) (1300032331/2500000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-32741587/2000000000) (32741587/2000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1080156189/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1055043677/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258866573/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5363837259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-339123601/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-259074289/2000000000) := imul_px (-339123601/2500000000) (-259074289/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (386405759/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (842009621/10000000000) := imul_nn (386405759/5000000000) (842009621/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1065333989/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (221487599/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2595467959/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3826669519/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (310769/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1272005/8388608) := rpow_mid 19 (by norm_num) rp215 rp216 h1 h2
  have hx19r : (84025455148445844963/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2628279843779243297/64000000000000000) := imul_nn (84025455148445844963/2048000000000000000) (2628279843779243297/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1745103/524288) (1765681/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6857/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436326659/2500000000) := cos_encl2 _ (6857/2048) (isub (-1228460817/1250000000) (-2436326659/2500000000) (imul_py (-305857467/312500000) (-2446388557/2500000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-5030949/1250000000) (5030949/1250000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-929196197/5000000000) := sin_encl2 _ (6857/2048) (iadd (-2242938623/10000000000) (-929196197/5000000000) (imul_py (-2050862971/10000000000) (-1025234023/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-48018913/2500000000) (48018913/2500000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1228460817/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2436326659/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2242938623/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-929196197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-372554851/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-180515003/1250000000) := imul_px (-372554851/2500000000) (-180515003/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-170053789/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-275388119/10000000000) := imul_px (-170053789/5000000000) (-275388119/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-84977083/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (385377983/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2255360381/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (17756407/50000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-138495213/5000000000) (152693197/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (15713188279/5000000000) (9906132999/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-7078542169/2500000000) (-3429785057/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (177201091/625000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (2780634717/1250000000) := iadd (177201091/625000000) (2780634717/1250000000) (iadd (7787346533/2500000000) (3105209887/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-370374359/625000000) (1074993819/1000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-638120877/5000000000) (-792900133/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-3231021991/5000000000) (-5232374261/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (1985693/200000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (9244111963/5000000000) := isub (1985693/200000000) (9244111963/5000000000) (isub (-5133089611/10000000000) (1503272493/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (83/128) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (19/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (101539689/2000000000) (535547599/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-1185892683/2500000000) (-5995751/15625000) hT hi19 (by norm_num)
  have hY := iadd (-4235872287/10000000000) (-3301733041/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5196121467/2500000000) (-20122486877/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (19363227/2000000000) (122226161/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-20906712029/10000000000) (-5054825753/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1165161133/5000000000) (-450439453/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-194759250641/1000000000) (-1943838617801/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2449350357/625000000) (1656237793/400000000) hT h2s (by norm_num)
  have g1 := imul_nx (280713627139/10000000000) (145117007207/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-1408247561/10000000000) (-53961759/500000000) hwi hi19 (by norm_num)
  have hZ := iadd (139652689789/5000000000) (144577389617/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3085197121/5000000000) (-2829724717/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (53531006059/10000000000) (66239097029/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-72409491271/10000000000) (-59190455493/10000000000) g3 g4 (by norm_num)
  have hPR2 : (571110757/1000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (6407809149/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9891350667/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (28681972681/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (571110757/1000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9891350667/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (41/64) (83/128) (7141/512) (1272005/8388608) (571110757/1000000000) (9891350667/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (83/128) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (28537/2048) ≤ t) (h4 : t ≤ (7141/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28537/2048) ≤ t ∧ t ≤ (7141/512) := ⟨h3, h4⟩
  have hM : (-45/128) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5351689/8388608) := rpow_mid 2 (by norm_num) rp183 rp184 h1 h2
  have hx2r : (9890170545806291259/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2474882008192457797/256000000000000000) := imul_nn (9890170545806291259/1024000000000000000) (2474882008192457797/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (55299/16384) (55453/16384) hx2r (by norm_num)
  have hd2 := dtrig _ (3461/1024) (77/16384) (by norm_num) hx2
  have hc2r : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9706229311/10000000000) := cos_encl2 _ (3461/1024) (isub (-4864261571/5000000000) (-9706229311/10000000000) (imul_py (-1943485977/2000000000) (-1214665321/1250000000) pt127.1 hd2.1 (by norm_num)) (imul_nx (-11093257/10000000000) (11093257/10000000000) pt127.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2314719319/10000000000) := sin_encl2 _ (3461/1024) (iadd (-150380221/625000000) (-2314719319/10000000000) (imul_py (-1180207231/5000000000) (-2360388393/10000000000) pt127.2 hd2.1 (by norm_num)) (imul_nx (-22834537/5000000000) (22834537/5000000000) pt127.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4864261571/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9706229311/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-150380221/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2314719319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3103258031/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3079424317/5000000000) := imul_px (-3103258031/5000000000) (-3079424317/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-12280093/80000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-734374053/5000000000) := imul_px (-12280093/80000000) (-734374053/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1896741969/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1920575683/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-12280093/80000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-734374053/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2057201/4194304) := rpow_mid 3 (by norm_num) rp185 rp186 h1 h2
  have hx3r : (15675549440847629293/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7845190353385321859/512000000000000000) := imul_nn (15675549440847629293/1024000000000000000) (7845190353385321859/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1437481/524288) (1445079/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2815/1024) (3799/524288) (by norm_num) hx3
  have hc3r : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2302832263/2500000000) := cos_encl2 _ (2815/1024) (isub (-9267012837/10000000000) (-2302832263/2500000000) (imul_py (-4619646111/5000000000) (-9239049667/10000000000) pt128.1 hd3.1 (by norm_num)) (imul_px (-5544123/2000000000) (5544123/2000000000) pt128.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3892582563/10000000000) := sin_encl2 _ (2815/1024) (iadd (3758585983/10000000000) (3892582563/10000000000) (imul_nn (478191757/1250000000) (382563449/1000000000) pt128.2 hd3.1 (by norm_num)) (imul_nx (-66948073/10000000000) (66948073/10000000000) pt128.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9267012837/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2302832263/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3758585983/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3892582563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-113630939/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-895862443/2000000000) := imul_px (-113630939/250000000) (-895862443/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1827736259/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1909214197/10000000000) := imul_nn (1827736259/10000000000) (1909214197/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-375876811/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-638160849/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (146362317/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (440466091/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1707111/4194304) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4r : (19780341091625852223/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (494976401638174499/25600000000000000) := imul_nn (19780341091625852223/1024000000000000000) (494976401638174499/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (489875/1048576) (509549/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (61/128) (9837/1048576) (by norm_num) hx4
  have hc4r : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8928805019/10000000000) := cos_encl2 _ (61/128) (isub (8842344869/10000000000) (8928805019/10000000000) (imul_nn (8885379437/10000000000) (8885770451/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-5379321/1250000000) (5379321/1250000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4670634111/10000000000) := sin_encl2 _ (61/128) (iadd (2251856097/5000000000) (4670634111/10000000000) (imul_nn (2293536111/5000000000) (4587274083/10000000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-20840007/2500000000) (20840007/2500000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8842344869/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8928805019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2251856097/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4670634111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1780063327/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3634085957/10000000000) := imul_nn (1780063327/5000000000) (3634085957/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (226661961/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (47524517/250000000) := imul_nn (226661961/1250000000) (47524517/250000000) hp4 hs4 (by norm_num)
  have hS4 : (351046629/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (748981277/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1053010161/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2341446771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5908561/16777216) := rpow_mid 5 (by norm_num) rp189 rp190 h1 h2
  have hx5r : (45928529707105286679/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1149299613269826359/51200000000000000) := imul_nn (45928529707105286679/2048000000000000000) (1149299613269826359/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3749835/1048576) (3772469/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3673/1024) (11317/1048576) (by norm_num) hx5
  have hc5r : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561106723/625000000) := cos_encl2 _ (3673/1024) (isub (-9071212133/10000000000) (-561106723/625000000) (imul_py (-4512361329/5000000000) (-9024197043/10000000000) pt130.1 hd5.1 (by norm_num)) (imul_nx (-1859579/400000000) (1859579/400000000) pt130.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-26311421/62500000) := sin_encl2 _ (3673/1024) (iadd (-1101220267/2500000000) (-26311421/62500000) (imul_py (-1076869913/2500000000) (-538403597/1250000000) pt130.2 hd5.1 (by norm_num)) (imul_nx (-12175177/1250000000) (12175177/1250000000) pt130.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9071212133/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-561106723/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1101220267/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-26311421/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-79866961/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-624447843/2000000000) := imul_px (-79866961/250000000) (-624447843/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-775650397/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-292816133/2000000000) := imul_px (-775650397/5000000000) (-292816133/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-3018011/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-126314107/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (69339941/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (438683053/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2624869/8388608) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6r : (51131439973334351977/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2558990873952779249/102400000000000000) := imul_nn (51131439973334351977/2048000000000000000) (2558990873952779249/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6414103/1048576) (6439145/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1569/256) (12521/1048576) (by norm_num) hx6
  have hc6r : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899575133/10000000000) := cos_encl2 _ (1569/256) (isub (9862171867/10000000000) (9899575133/10000000000) (imul_nn (9880521267/10000000000) (9881225733/10000000000) pt131.1 hd6.1 (by norm_num)) (imul_nx (-91747/50000000) (91747/50000000) pt131.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354644189/2500000000) := sin_encl2 _ (1569/256) (iadd (-827334439/5000000000) (-354644189/2500000000) (imul_py (-307335519/2000000000) (-1536568039/10000000000) pt131.2 hd6.1 (by norm_num)) (imul_px (-117991283/10000000000) (117991283/10000000000) pt131.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9862171867/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9899575133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-827334439/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-354644189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1521530359/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1548831933/5000000000) := imul_nn (1521530359/5000000000) (1548831933/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-258880201/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-54714307/1250000000) := imul_px (-258880201/5000000000) (-54714307/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (265675531/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2971349759/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18479563/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8793033/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1187591/4194304) := rpow_mid 7 (by norm_num) rp193 rp194 h1 h2
  have hx7r : (55530437923564813523/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3473936093602588191/128000000000000000) := imul_nn (55530437923564813523/2048000000000000000) (3473936093602588191/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (259749/131072) (263131/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4085/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3994629183/10000000000) := cos_encl2 _ (4085/2048) (isub (-2115083637/5000000000) (-3994629183/10000000000) (imul_py (-4112569357/10000000000) (-41122271/100000000) pt132.1 hd7.1 (by norm_num)) (imul_px (-117597917/10000000000) (117597917/10000000000) pt132.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1833650431/2000000000) := sin_encl2 _ (4085/2048) (iadd (1132672317/1250000000) (1833650431/2000000000) (imul_nn (9114436053/10000000000) (4557597319/5000000000) pt132.2 hd7.1 (by norm_num)) (imul_nx (-53057517/10000000000) (53057517/10000000000) pt132.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2115083637/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3994629183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1132672317/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1833650431/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1197745463/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1113988377/10000000000) := imul_px (-1197745463/10000000000) (-1113988377/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (315870069/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2595933377/10000000000) := imul_nn (315870069/1250000000) (2595933377/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1459009847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (928680691/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1281959839/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3035585027/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2178175/8388608) := rpow_mid 8 (by norm_num) rp195 rp196 h1 h2
  have hx8r : (59341023274890797837/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14849292049142071507/512000000000000000) := imul_nn (59341023274890797837/2048000000000000000) (14849292049142071507/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4028761/1048576) (4057767/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7897/2048) (14503/1048576) (by norm_num) hx8
  have hc8r : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7463762537/10000000000) := cos_encl2 _ (7897/2048) (isub (-7645711091/10000000000) (-7463762537/10000000000) (imul_py (-3777549069/5000000000) (-755437549/1000000000) pt133.1 hd8.1 (by norm_num)) (imul_nx (-90612953/10000000000) (90612953/10000000000) pt133.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-128925021/200000000) := sin_encl2 _ (7897/2048) (iadd (-415991807/625000000) (-128925021/200000000) (imul_py (-3275686651/5000000000) (-327537333/500000000) pt133.2 hd8.1 (by norm_num)) (imul_nx (-10449561/1000000000) (10449561/1000000000) pt133.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7645711091/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7463762537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-415991807/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-128925021/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1985275359/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1906798391/10000000000) := imul_px (-1985275359/10000000000) (-1906798391/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1728254231/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-411712627/2500000000) := imul_px (-1728254231/10000000000) (-411712627/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-65783189/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-49437009/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (835665447/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1388734519/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2018011/8388608) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9r : (15675549440854249877/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15690380706764309651/512000000000000000) := imul_nn (15675549440854249877/512000000000000000) (15690380706764309651/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1437481/262144) (1445079/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2815/512) (3799/262144) (by norm_num) hx9
  have hc9r : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3587675847/5000000000) := cos_encl2 _ (2815/512) (isub (1742428471/2500000000) (3587675847/5000000000) (imul_nn (7072161427/10000000000) (7072904151/10000000000) pt134.1 hd9.1 (by norm_num)) (imul_nx (-102447543/10000000000) (102447543/10000000000) pt134.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1393197577/2000000000) := sin_encl2 _ (2815/512) (iadd (-7171731771/10000000000) (-1393197577/2000000000) (imul_py (-7069230997/10000000000) (-7068488659/10000000000) pt134.2 hd9.1 (by norm_num)) (imul_px (-51250387/5000000000) (51250387/5000000000) pt134.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1742428471/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3587675847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7171731771/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1393197577/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (206017003/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1726143199/10000000000) := imul_nn (206017003/1250000000) (1726143199/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-172527237/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-411813733/2500000000) := imul_px (-172527237/1000000000) (-411813733/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (70116907/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (167670619/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-889606923/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-258520413/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3769491/16777216) := rpow_mid 10 (by norm_num) rp199 rp200 h1 h2
  have hx10r : (6570887079874438007/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8221380074538426129/256000000000000000) := imul_nn (6570887079874438007/204800000000000000) (8221380074538426129/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350403/524288) (366397/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (175/256) (7997/524288) (by norm_num) hx10
  have hc10r : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7849415609/10000000000) := cos_encl2 _ (175/256) (isub (7655842039/10000000000) (7849415609/10000000000) (imul_nn (7752177873/10000000000) (310123191/400000000) pt135.1 hd10.1 (by norm_num)) (imul_px (-48167917/5000000000) (48167917/5000000000) pt135.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3217045921/5000000000) := sin_encl2 _ (175/256) (iadd (19365127/31250000) (3217045921/5000000000) (imul_nn (3157549443/5000000000) (1578958399/2500000000) pt135.2 hd10.1 (by norm_num)) (imul_px (-59129123/5000000000) (59129123/5000000000) pt135.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7655842039/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7849415609/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19365127/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3217045921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (422359911/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1763600201/10000000000) := imul_nn (422359911/2500000000) (1763600201/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (341869261/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (361401607/2500000000) := imul_nn (341869261/2500000000) (361401607/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (702827539/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3440306391/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (477870121/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (237417203/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3543579/16777216) := rpow_mid 11 (by norm_num) rp201 rp202 h1 h2
  have hx11r : (34214368699910187029/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (17123370143059537083/512000000000000000) := imul_nn (34214368699910187029/1024000000000000000) (17123370143059537083/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2093221/1048576) (2126683/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4121/2048) (16731/1048576) (by norm_num) hx11
  have hc11r : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2063672237/5000000000) := cos_encl2 _ (4121/2048) (isub (-4416419259/10000000000) (-2063672237/5000000000) (imul_py (-4272153781/10000000000) (-133487811/312500000) pt136.1 hd11.1 (by norm_num)) (imul_px (-72132739/5000000000) (72132739/5000000000) pt136.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9109665051/10000000000) := sin_encl2 _ (4121/2048) (iadd (8972181773/10000000000) (9109665051/10000000000) (imul_nn (9040347939/10000000000) (1808299777/2000000000) pt136.2 hd11.1 (by norm_num)) (imul_nx (-34083083/5000000000) (34083083/5000000000) pt136.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4416419259/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2063672237/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8972181773/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9109665051/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-932808551/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-213892931/2500000000) := imul_px (-932808551/10000000000) (-213892931/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (116242191/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1924086677/10000000000) := imul_nn (116242191/625000000) (1924086677/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (375700321/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2584734667/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2337745177/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (777793173/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3349181/16777216) := rpow_mid 12 (by norm_num) rp203 rp204 h1 h2
  have hx12r : (70911781064973416831/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17744718386142484913/512000000000000000) := imul_nn (70911781064973416831/2048000000000000000) (17744718386142484913/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3364841/1048576) (3399703/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3303/1024) (17431/1048576) (by norm_num) hx12
  have hc12r : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9949423331/10000000000) := cos_encl2 _ (3303/1024) (isub (-1995738517/2000000000) (-9949423331/10000000000) (imul_py (-79717971/80000000) (-9963369541/10000000000) pt137.1 hd12.1 (by norm_num)) (imul_nx (-1394621/1000000000) (1394621/1000000000) pt137.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-336590367/5000000000) := sin_encl2 _ (3303/1024) (iadd (-1004594517/10000000000) (-336590367/5000000000) (imul_py (-167789117/2000000000) (-419414833/5000000000) pt137.2 hd12.1 (by norm_num)) (imul_nx (-41412233/2500000000) (41412233/2500000000) pt137.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1995738517/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9949423331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1004594517/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-336590367/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1992013909/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-194798151/1000000000) := imul_px (-1992013909/10000000000) (-194798151/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-200543933/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-131800967/10000000000) := imul_px (-200543933/10000000000) (-131800967/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7094519/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (636753157/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (534300311/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (119174869/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (397473/2097152) := rpow_mid 13 (by norm_num) rp205 rp206 h1 h2
  have hx13r : (73195959813853113663/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1831630336163921263/51200000000000000) := imul_nn (73195959813853113663/2048000000000000000) (1831630336163921263/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4534341/1048576) (4570043/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8891/2048) (17851/1048576) (by norm_num) hx13
  have hc13r : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1733523147/5000000000) := cos_encl2 _ (8891/2048) (isub (-236554883/625000000) (-1733523147/5000000000) (imul_py (-906556237/2500000000) (-1812849737/5000000000) pt138.1 hd13.1 (by norm_num)) (imul_nx (-7932659/500000000) (7932659/500000000) pt138.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-925627771/1000000000) := sin_encl2 _ (8891/2048) (iadd (-9381094171/10000000000) (-925627771/1000000000) (imul_py (-9319361171/10000000000) (-931801071/1000000000) pt138.2 hd13.1 (by norm_num)) (imul_nx (-61733/10000000) (61733/10000000) pt138.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-236554883/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1733523147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9381094171/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-925627771/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-358673779/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-161017811/2500000000) := imul_px (-358673779/5000000000) (-161017811/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1777997801/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-343906703/2000000000) := imul_px (-1777997801/10000000000) (-343906703/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-415429931/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7318087/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (359203443/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (125983821/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1484373/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3030595/16777216) := rpow_mid 14 (by norm_num) rp207 rp208 h1 h2
  have hx14r : (941384737690048123/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2355688548848617679/64000000000000000) := imul_nn (941384737690048123/25600000000000000) (2355688548848617679/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (702141/131072) (706755/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (11007/2048) (2307/131072) (by norm_num) hx14
  have hc14r : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6286741411/10000000000) := cos_encl2 _ (11007/2048) (isub (6008154611/10000000000) (6286741411/10000000000) (imul_nn (307348593/500000000) (3073962081/5000000000) pt139.1 hd14.1 (by norm_num)) (imul_nx (-138817249/10000000000) (138817249/10000000000) pt139.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7777458301/10000000000) := sin_encl2 _ (11007/2048) (iadd (-1599019871/2000000000) (-7777458301/10000000000) (imul_py (-394344483/500000000) (-1971416999/2500000000) pt139.2 hd14.1 (by norm_num)) (imul_px (-21641939/2000000000) (21641939/2000000000) pt139.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6008154611/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6286741411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1599019871/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7777458301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1063149271/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (567810747/5000000000) := imul_nn (1063149271/10000000000) (567810747/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-361053767/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-688114709/5000000000) := imul_px (-361053767/2500000000) (-688114709/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (232289409/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1128303407/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8680093/80000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-14548901/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (2837329/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2898001/16777216) := rpow_mid 15 (by norm_num) rp209 rp210 h1 h2
  have hx15r : (77279628588826970527/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (75539790961239319/2000000000000000) := imul_nn (77279628588826970527/2048000000000000000) (75539790961239319/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (36361/1048576) (74231/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/512) (18935/1048576) (by norm_num) hx15
  have hc15r : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995616919/10000000000) := cos_encl2 _ (27/512) (isub (9974952223/10000000000) (9995616919/10000000000) (imul_nn (9984470491/10000000000) (9986098651/10000000000) pt140.1 hd15.1 (by norm_num)) (imul_px (-2379567/2500000000) (2379567/2500000000) pt140.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176856643/2500000000) := sin_encl2 _ (27/512) (iadd (346686223/10000000000) (176856643/2500000000) (imul_nn (527013427/10000000000) (65887421/1250000000) pt140.2 hd15.1 (by norm_num)) (imul_px (-45081801/2500000000) (45081801/2500000000) pt140.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974952223/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995616919/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (346686223/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (176856643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1686943841/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (863293047/5000000000) := imul_nn (1686943841/10000000000) (863293047/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (14657719/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (7637303/625000000) := imul_nn (14657719/2500000000) (7637303/625000000) hp15 hs15 (by norm_num)
  have hS15 : (7676933/40000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2854889501/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1026380749/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (145141/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2719667/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2779225/16777216) := rpow_mid 16 (by norm_num) rp211 rp212 h1 h2
  have hx16r : (39560682183264917077/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4949764016380166829/128000000000000000) := imul_nn (39560682183264917077/1024000000000000000) (4949764016380166829/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (244933/262144) (254523/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1951/2048) (4795/262144) (by norm_num) hx16
  have hc16r : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5944428927/10000000000) := cos_encl2 _ (1951/2048) (isub (5645328013/10000000000) (5944428927/10000000000) (imul_nn (5794393719/10000000000) (5795363221/10000000000) pt141.1 hd16.1 (by norm_num)) (imul_px (-74532853/5000000000) (74532853/5000000000) pt141.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1651093967/2000000000) := sin_encl2 _ (1951/2048) (iadd (2010523763/2500000000) (1651093967/2000000000) (imul_nn (1629620157/2000000000) (4074732051/5000000000) pt141.2 hd16.1 (by norm_num)) (imul_px (-106005733/10000000000) (106005733/10000000000) pt141.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5645328013/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5944428927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2010523763/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1651093967/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (457567343/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (984722703/10000000000) := imul_nn (457567343/5000000000) (984722703/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (325915523/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (273511507/2000000000) := imul_nn (325915523/2500000000) (273511507/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (44286999/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (959903051/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (277281343/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (54934527/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2613589/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1336045/8388608) := rpow_mid 17 (by norm_num) rp217 rp218 h1 h2
  have hx17r : (20212852299826352803/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20231976489911829651/512000000000000000) := imul_nn (20212852299826352803/512000000000000000) (20231976489911829651/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1865533/1048576) (1904835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1841/1024) (19651/1048576) (by norm_num) hx17
  have hc17r : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-258512679/1250000000) := cos_encl2 _ (1841/1024) (isub (-486737937/2000000000) (-258512679/1250000000) (imul_py (-562773303/2500000000) (-450139581/2000000000) pt142.1 hd17.1 (by norm_num)) (imul_px (-182596473/10000000000) (182596473/10000000000) pt142.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2446380521/2500000000) := sin_encl2 _ (1841/1024) (iadd (1212429647/1250000000) (2446380521/2500000000) (imul_nn (1948324827/2000000000) (77946681/80000000) pt142.2 hd17.1 (by norm_num)) (imul_nx (-42186959/10000000000) (42186959/10000000000) pt142.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-486737937/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-258512679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1212429647/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2446380521/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-387611263/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-80543267/2500000000) := imul_px (-387611263/10000000000) (-80543267/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (377749537/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (62341203/400000000) := imul_nn (377749537/2500000000) (62341203/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2446756673/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (109919973/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1788279491/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (11727573/40000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1236599697/10000000000) (-420536303/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (12459016561/5000000000) (20445946971/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-6589391471/10000000000) (-1369235539/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (8546020977/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (1728693959/500000000) := iadd (8546020977/5000000000) (1728693959/500000000) (iadd (947257337/400000000) (5006352667/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1065415881/312500000) (981173159/200000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1030743721/10000000000) (-24588843/400000000) hM hI17 (by norm_num)
  have f3 := icmul (6421742129/2500000000) (1059800451/400000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1026627249/1250000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4880486631/2000000000) := isub (1026627249/1250000000) (4880486631/2000000000) (isub (34708029267/10000000000) (50089401671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (83/128) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (19/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6921687/625000000) (27253917/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (21054372143/10000000000) (21737232941/10000000000) hT hi17 (by norm_num)
  have hY := iadd (4233023827/2000000000) (10936751263/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1081223449/2000000000) (-4489185957/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-54792073/1000000000) (-519405613/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-305419477/625000000) (-3941265227/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2307128907/10000000000) (-1114501953/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1947569313051/10000000000) (-971907712221/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4136680603/1000000000) (43585205079/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (62624497891/10000000000) (37744990061/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (625051673/1000000000) (1358577059/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (68875014621/10000000000) (82282865417/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1689411639/10000000000) (-1332727081/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-151767267377/5000000000) (-146855075319/5000000000) hw hi17 (by norm_num)
  have hZI := isub (292020738999/10000000000) (302201807673/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6492913311/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (24394666993/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2323024963/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (14163585191/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6492913311/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2323024963/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (83/128) (21/32) (7141/512) (1336045/8388608) (6492913311/10000000000) (2323024963/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp220 rp221 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (1232762260624206399/128000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1760197/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3433/1024) (2501/524288) (by norm_num) hx2
  have hc2r : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9768232359/10000000000) := cos_encl2 _ (3433/1024) (isub (-4894160077/5000000000) (-9768232359/10000000000) (imul_py (-1955666377/2000000000) (-2444555157/2500000000) pt219.1 hd2.1 (by norm_num)) (imul_nx (-9988269/10000000000) (9988269/10000000000) pt219.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25589813/125000000) := sin_encl2 _ (3433/1024) (iadd (-2140499607/10000000000) (-25589813/125000000) (imul_py (-523463559/2500000000) (-2093830411/10000000000) pt219.2 hd2.1 (by norm_num)) (imul_nx (-46645371/10000000000) (46645371/10000000000) pt219.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4894160077/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9768232359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2140499607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-25589813/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3105470137/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3065712133/5000000000) := imul_px (-3105470137/5000000000) (-3065712133/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1358201919/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1284998101/10000000000) := imul_px (-1358201919/10000000000) (-1284998101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1894529863/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1934287867/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1358201919/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1284998101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp223 rp224 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (1953881955394576073/128000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2829387/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5541/2048) (7605/1048576) (by norm_num) hx3
  have hc3r : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9033501447/10000000000) := cos_encl2 _ (5541/2048) (isub (-9095002023/10000000000) (-9033501447/10000000000) (imul_py (-1133046367/1250000000) (-4532066267/5000000000) pt222.1 hd3.1 (by norm_num)) (imul_px (-30631087/10000000000) (30631087/10000000000) pt222.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (34313197/80000000) := sin_encl2 _ (5541/2048) (iadd (4157556341/10000000000) (34313197/80000000) (imul_nn (4223297443/10000000000) (4223408523/10000000000) pt222.2 hd3.1 (by norm_num)) (imul_nx (-32870551/5000000000) (32870551/5000000000) pt222.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9095002023/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9033501447/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556341/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (34313197/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4422747077/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4318074401/10000000000) := imul_px (-4422747077/10000000000) (-4318074401/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (62104371/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2085741589/10000000000) := imul_nn (62104371/312500000) (2085741589/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-633687351/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-449498667/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (629137953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (12511617/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp226 rp227 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (2465524521250066803/128000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216079/524288) (225777/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (863/2048) (4849/524288) (by norm_num) hx4
  have hc4r : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2290763971/2500000000) := cos_encl2 _ (863/2048) (isub (9087006103/10000000000) (2290763971/2500000000) (imul_nn (2281208963/2500000000) (1825045227/2000000000) pt225.1 hd4.1 (by norm_num)) (imul_px (-37829749/10000000000) (37829749/10000000000) pt225.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4174659367/10000000000) := sin_encl2 _ (863/2048) (iadd (4005690857/10000000000) (4174659367/10000000000) (imul_nn (2045043821/5000000000) (2045131291/5000000000) pt225.2 hd4.1 (by norm_num)) (imul_px (-16879357/2000000000) (16879357/2000000000) pt225.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9087006103/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2290763971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4005690857/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4174659367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3580235393/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (737850969/2000000000) := imul_nn (3580235393/10000000000) (737850969/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (315644471/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (840406437/5000000000) := imul_nn (315644471/2000000000) (840406437/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1473274021/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1619878089/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (551840077/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1240778181/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp229 rp230 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (5724770654524775019/256000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841731/524288) (1852861/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (451/128) (5565/524288) (by norm_num) hx5
  have hc5r : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9239712139/10000000000) := cos_encl2 _ (451/128) (isub (-1164917549/1250000000) (-9239712139/10000000000) (imul_py (-2319946911/2500000000) (-9279264887/10000000000) pt228.1 hd5.1 (by norm_num)) (imul_nx (-9888187/2500000000) (9888187/2500000000) pt228.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90690539/250000000) := sin_encl2 _ (451/128) (iadd (-1912415071/5000000000) (-90690539/250000000) (imul_py (-3726330809/10000000000) (-3726120893/10000000000) pt228.2 hd5.1 (by norm_num)) (imul_nx (-98499333/10000000000) (98499333/10000000000) pt228.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1164917549/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9239712139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912415071/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-90690539/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1620526997/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1566779079/5000000000) := imul_px (-1620526997/5000000000) (-1566779079/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1330188671/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1230272433/10000000000) := imul_px (-1330188671/10000000000) (-1230272433/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-9203311/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5309901/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (877171637/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1251283929/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp232 rp233 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (6373288432040869397/256000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6364973/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12407/2048) (12589/1048576) (by norm_num) hx6
  have hc6r : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774557977/10000000000) := cos_encl2 _ (12407/2048) (isub (1944053067/2000000000) (9774557977/10000000000) (imul_nn (2436765099/2500000000) (2436940729/2500000000) pt231.1 hd6.1 (by norm_num)) (imul_nx (-26795061/10000000000) (26795061/10000000000) pt231.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057325637/5000000000) := sin_encl2 _ (12407/2048) (iadd (-1174435813/5000000000) (-1057325637/5000000000) (imul_py (-3570947/16000000) (-89267241/400000000) pt231.2 hd6.1 (by norm_num)) (imul_px (-117029751/10000000000) (117029751/10000000000) pt231.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1944053067/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9774557977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1174435813/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057325637/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2916470213/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (754007397/2500000000) := imul_nn (2916470213/10000000000) (754007397/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-362382951/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-15862009/250000000) := imul_px (-362382951/5000000000) (-15862009/250000000) hp6 hs6 (by norm_num)
  have hS6 : (2621964261/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (390278451/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30481147/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (616803569/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp235 rp236 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (6921602400186426103/256000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (249631/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3927/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-818939583/2500000000) := cos_encl2 _ (3927/2048) (isub (-879894729/2500000000) (-818939583/2500000000) (imul_py (-424726377/1250000000) (-424690779/1250000000) pt234.1 hd7.1 (by norm_num)) (imul_px (-1217679/100000000) (1217679/100000000) pt234.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9449037211/10000000000) := sin_encl2 _ (3927/2048) (iadd (468013273/500000000) (9449037211/10000000000) (imul_nn (23510643/25000000) (9405045471/10000000000) pt234.2 hd7.1 (by norm_num)) (imul_nx (-2199587/500000000) (2199587/500000000) pt234.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-879894729/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-818939583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (468013273/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9449037211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-981511429/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-443079221/5000000000) := imul_px (-981511429/10000000000) (-443079221/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (316517483/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (131753517/500000000) := imul_nn (316517483/1250000000) (131753517/500000000) hp7 hs7 (by norm_num)
  have hS7 : (51264151/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1118034583/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2684545599/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3251873909/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp238 rp239 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (7396573563751850857/256000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3971723/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7729/2048) (14475/1048576) (by norm_num) hx8
  have hc8r : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3992075441/5000000000) := cos_encl2 _ (7729/2048) (isub (-4074047869/5000000000) (-3992075441/5000000000) (imul_py (-2016626901/2500000000) (-1008217377/1250000000) pt237.1 hd8.1 (by norm_num)) (imul_nx (-40794067/5000000000) (40794067/5000000000) pt237.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899183557/5000000000) := sin_encl2 _ (7729/2048) (iadd (-6021637427/10000000000) (-2899183557/5000000000) (imul_py (-5910283841/10000000000) (-59097207/100000000) pt237.2 hd8.1 (by norm_num)) (imul_nx (-55676793/5000000000) (55676793/5000000000) pt237.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4074047869/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3992075441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6021637427/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899183557/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2081630263/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-197453547/1000000000) := imul_px (-2081630263/10000000000) (-197453547/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1538374499/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1433976099/10000000000) := imul_px (-1538374499/10000000000) (-1433976099/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-441177431/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (255404/9765625) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (11461711/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (181789781/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp241 rp242 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (1953881955395401297/64000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5658775/1048576) (5689193/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5541/1024) (15209/1048576) (by norm_num) hx9
  have hc9r : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6543617401/10000000000) := cos_encl2 _ (5541/1024) (isub (6320834143/10000000000) (6543617401/10000000000) (imul_nn (6431887453/10000000000) (6432564091/10000000000) pt240.1 hd9.1 (by norm_num)) (imul_nx (-11105331/1000000000) (11105331/1000000000) pt240.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512480443/2000000000) := sin_encl2 _ (5541/1024) (iadd (-1549961797/2000000000) (-1512480443/2000000000) (imul_py (-1914127073/2500000000) (-1913925727/2500000000) pt240.2 hd9.1 (by norm_num)) (imul_px (-93300693/10000000000) (93300693/10000000000) pt240.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6320834143/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6543617401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1549961797/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512480443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1444249999/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (48355577/312500000) := imul_nn (1444249999/10000000000) (48355577/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-916304147/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1727936399/10000000000) := imul_px (-916304147/5000000000) (-1727936399/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (125384071/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11305701/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-343218597/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (89961411/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp244 rp245 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (819029517577649227/25600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (302729/524288) (318839/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (607/1024) (8055/524288) (by norm_num) hx10
  have hc10r : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189887933/5000000000) := cos_encl2 _ (607/1024) (isub (2051783581/2500000000) (4189887933/5000000000) (imul_nn (4146482831/5000000000) (518371533/625000000) pt243.1 hd10.1 (by norm_num)) (imul_px (-42915669/5000000000) (42915669/5000000000) pt243.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5714060043/10000000000) := sin_encl2 _ (607/1024) (iadd (2729274729/5000000000) (5714060043/10000000000) (imul_nn (2792987539/5000000000) (5586634423/10000000000) pt243.2 hd10.1 (by norm_num)) (imul_px (-6371281/500000000) (6371281/500000000) pt243.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2051783581/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189887933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2729274729/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5714060043/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1747093789/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (924597491/5000000000) := imul_nn (1747093789/10000000000) (924597491/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (580994381/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1260941979/10000000000) := imul_nn (580994381/5000000000) (1260941979/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2750166357/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1829053571/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (29721973/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (135090339/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp246 rp247 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (4264656742670236369/128000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994011/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3927/2048) (16613/1048576) (by norm_num) hx11
  have hc11r : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12993507/40000000) := cos_encl2 _ (3927/2048) (isub (-3546818833/10000000000) (-12993507/40000000) (imul_py (-424726377/1250000000) (-3397384567/10000000000) pt234.1 hd11.1 (by norm_num)) (imul_px (-149007817/10000000000) (149007817/10000000000) pt234.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9458878321/10000000000) := sin_encl2 _ (3927/2048) (iadd (374001289/400000000) (9458878321/10000000000) (imul_nn (376154603/400000000) (9405045471/10000000000) pt234.2 hd11.1 (by norm_num)) (imul_nx (-1076657/200000000) (1076657/200000000) pt234.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546818833/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-12993507/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (374001289/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9458878321/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-45952099/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-324302591/5000000000) := imul_px (-45952099/625000000) (-324302591/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (933463053/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1960766911/10000000000) := imul_nn (933463053/5000000000) (1960766911/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2014932773/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (75237549/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1171238837/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3311670301/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp249 rp250 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (8838812953292583091/256000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630773/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1601/512) (8651/524288) (by norm_num) hx12
  have hc12r : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995151751/10000000000) := cos_encl2 _ (1601/512) (isub (-10001343947/10000000000) (-9995151751/10000000000) (imul_py (-9998928441/10000000000) (-9997567257/10000000000) pt248.1 hd12.1 (by norm_num)) (imul_px (-1207753/5000000000) (1207753/5000000000) pt248.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (155688553/5000000000) := sin_encl2 _ (1601/512) (iadd (-9308461/5000000000) (155688553/5000000000) (imul_nn (146370127/10000000000) (146390057/10000000000) pt248.2 hd12.1 (by norm_num)) (imul_nx (-164987049/10000000000) (164987049/10000000000) pt248.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-10001343947/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9995151751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9308461/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (155688553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-391629989/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-941204757/5000000000) := imul_px (-391629989/2000000000) (-941204757/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-3644983/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (30482057/5000000000) := imul_px (-3644983/10000000000) (30482057/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (14195707/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (563546223/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2338832691/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (674526883/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2994255/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3116699/16777216) := rpow_mid 13 (by norm_num) rp252 rp253 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (9123524864487350643/256000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1106989/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8683/2048) (4435/262144) (by norm_num) hx13
  have hc13r : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100281129/2500000000) := cos_encl2 _ (8683/2048) (isub (-2351522137/5000000000) (-1100281129/2500000000) (imul_py (-4552410149/10000000000) (-4551758641/10000000000) pt251.1 hd13.1 (by norm_num)) (imul_nx (-1205073/80000000) (1205073/80000000) pt251.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8825389753/10000000000) := sin_encl2 _ (8683/2048) (iadd (-4490350497/5000000000) (-8825389753/10000000000) (imul_py (-1112960311/1250000000) (-8902408259/10000000000) pt251.2 hd13.1 (by norm_num)) (imul_nx (-38509253/5000000000) (38509253/5000000000) pt251.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351522137/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1100281129/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4490350497/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8825389753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-873683297/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-392737659/5000000000) := imul_px (-873683297/10000000000) (-392737659/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-83417123/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1575080597/10000000000) := imul_px (-83417123/500000000) (-1575080597/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-816900469/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (42702141/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (670490231/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (898776909/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1424409/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2968751/16777216) := rpow_mid 14 (by norm_num) rp255 rp256 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (117339086517976703/3200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5507681/1048576) (5544351/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10793/2048) (18335/1048576) (by norm_num) hx14
  have hc14r : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5440139267/10000000000) := cos_encl2 _ (10793/2048) (isub (321412211/625000000) (5440139267/10000000000) (imul_nn (1058192567/2000000000) (165367869/312500000) pt254.1 hd14.1 (by norm_num)) (imul_nx (-148367459/10000000000) (148367459/10000000000) pt254.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-524455403/625000000) := sin_encl2 _ (10793/2048) (iadd (-4288821703/5000000000) (-524455403/625000000) (imul_py (-4242556751/5000000000) (-265119261/312500000) pt254.2 hd14.1 (by norm_num)) (imul_px (-5783119/625000000) (5783119/625000000) pt254.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321412211/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5440139267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288821703/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-524455403/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (109153377/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (962639981/10000000000) := imul_nn (109153377/1250000000) (962639981/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1517825571/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1424863807/10000000000) := imul_px (-1517825571/10000000000) (-1424863807/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (56326547/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1304257109/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-42366767/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (372690011/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (84993/524288) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1418667/8388608) := rpow_mid 15 (by norm_num) rp258 rp259 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (9632534565317220947/256000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3256425/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12757/2048) (9367/524288) (by norm_num) hx15
  have hc15r : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9995000857/10000000000) := cos_encl2 _ (12757/2048) (isub (997405643/1000000000) (9995000857/10000000000) (imul_nn (9983731817/10000000000) (998532547/1000000000) pt257.1 hd15.1 (by norm_num)) (imul_nx (-9675387/10000000000) (9675387/10000000000) pt257.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363063353/10000000000) := sin_encl2 _ (12757/2048) (iadd (-1151917/16000000) (-363063353/10000000000) (imul_py (-108309791/2000000000) (-541462523/10000000000) pt257.2 hd15.1 (by norm_num)) (imul_px (-17839917/1000000000) (17839917/1000000000) pt257.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (997405643/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9995000857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1151917/16000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363063353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (808453539/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (845168703/5000000000) := imul_nn (808453539/5000000000) (845168703/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-121756393/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-11771333/2000000000) := imul_px (-121756393/10000000000) (-11771333/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (13385869/80000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (598918903/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-969091733/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (156916673/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1302181/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (339959/2097152) := rpow_mid 16 (by norm_num) rp261 rp262 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (4931049042501780497/128000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864317/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (863/1024) (19395/1048576) (by norm_num) hx16
  have hc16r : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6792025289/10000000000) := cos_encl2 _ (863/1024) (isub (6514737287/10000000000) (6792025289/10000000000) (imul_nn (6652812173/10000000000) (6653950403/10000000000) pt260.1 hd16.1 (by norm_num)) (imul_px (-69037443/5000000000) (69037443/5000000000) pt260.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1517597817/2000000000) := sin_encl2 _ (863/1024) (iadd (3670281183/5000000000) (1517597817/2000000000) (imul_nn (7463637249/10000000000) (3732457101/5000000000) pt260.2 hd16.1 (by norm_num)) (imul_px (-123074883/10000000000) (123074883/10000000000) pt260.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514737287/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6792025289/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3670281183/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1517597817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (505648083/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1101021827/10000000000) := imul_nn (505648083/5000000000) (1101021827/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (71218169/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (307512901/2500000000) := imul_nn (71218169/625000000) (307512901/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2684529791/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2047808171/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (170398971/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (30877699/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (625103/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1306797/8388608) := rpow_mid 17 (by norm_num) rp264 rp265 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (2519434966201154183/64000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873817/524288) (893607/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (863/512) (9895/524288) (by norm_num) hx17
  have hc17r : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-957293957/10000000000) := cos_encl2 _ (863/512) (isub (-166559967/1250000000) (-957293957/10000000000) (imul_py (-143123601/1250000000) (-228956977/2000000000) pt263.1 hd17.1 (by norm_num)) (imul_px (-11718183/625000000) (11718183/625000000) pt263.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (155560053/156250000) := sin_encl2 _ (863/512) (iadd (1238856859/1250000000) (155560053/156250000) (imul_nn (2483116123/2500000000) (2483558443/2500000000) pt263.2 hd17.1 (by norm_num)) (imul_nx (-1080481/500000000) (1080481/500000000) pt263.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-166559967/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-957293957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1238856859/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (155560053/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-103788407/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-2229241/156250000) := imul_px (-103788407/5000000000) (-2229241/156250000) hp17 hc17 (by norm_num)
  have hi17 : (738537921/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (7754723/50000000) := imul_nn (738537921/5000000000) (7754723/50000000) hp17 hs17 (by norm_num)
  have hS17 : (2476952977/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1976472459/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1647474813/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (61896591/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-84926551/625000000) (-162550039/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (715340321/312500000) (5380250859/1250000000) hT hI17 (by norm_num)
  have e3 := icmul (-1764402919/5000000000) (-37897097/156250000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9001629809/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (39803842469/10000000000) := iadd (9001629809/5000000000) (39803842469/10000000000) (iadd (1345754091/625000000) (42229256677/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34416100543/10000000000) (54976430713/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-531923829/5000000000) (-540577673/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (12555144657/5000000000) (131830291/50000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (536913751/625000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (30929989057/10000000000) := isub (536913751/625000000) (30929989057/10000000000) (isub (4369584777/1250000000) (56040278371/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (46814061/10000000000) (7135453/1000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (4104655289/2000000000) (5392523809/2500000000) hT hi17 (by norm_num)
  have hY := iadd (10285045253/5000000000) (10820724883/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1443459569/5000000000) (-1982352559/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-533137207/10000000000) (-48466551/1000000000) hM hi17 (by norm_num)
  have hYI := isub (-600563407/2500000000) (-181151919/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60517340377/312500000) (-483183326721/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (10855102539/2500000000) (2987985611/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (2757458131/1000000000) (5024798683/1250000000) hw hr17 (by norm_num)
  have g2 := imul_nn (6413523889/10000000000) (3707360119/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (33988105199/10000000000) (23806554851/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-496189227/5000000000) (-309742587/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-150174467623/5000000000) (-142739683831/5000000000) hw hi17 (by norm_num)
  have hZI := isub (35560873651/1250000000) (37466181259/1250000000) g3 g4 (by norm_num)
  have hPR2 : (7349143093/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (29752194813/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2677442939/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (16800188941/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7349143093/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2677442939/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (21/32) (43/64) (28483/2048) (1306797/8388608) (7349143093/10000000000) (2677442939/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c97
end EM

#print axioms EM.RB2_H_c97.tile0
#print axioms EM.RB2_H_c97.tile1
#print axioms EM.RB2_H_c97.tile2
#print axioms EM.RB2_H_c97.tile3
#print axioms EM.RB2_H_c97.tile4
#print axioms EM.RB2_H_c97.tile5
#print axioms EM.RB2_H_c97.tile6
#print axioms EM.RB2_H_c97.tile7
#print axioms EM.RB2_H_c97.tile8
#print axioms EM.RB2_H_c97.tile9
